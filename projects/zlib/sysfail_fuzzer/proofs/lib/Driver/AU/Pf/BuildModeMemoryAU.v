(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr Cells Frame Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Frame.
  Variables a mode lo sp:Z.
  Variable v:vmc.
  Variable payload:list byte.
  Definition writes := [(a+16,a+24);(sp-16,sp);(mode,mode+16)].
  Definition input_writes := [(a+16,a+24);(sp-16,sp)].

  Record layout : Prop := Layout {
    input_pre : u8_pre a v payload;
    input_area : amem_rng a VSIZE;
    payload_area : amem_rng (mv_prog v) (mv_prog_len v);
    buffer_area : amem_rng mode 16;
    call_area : amem_rng (sp-16) 16;
    input_positive : 0<mv_prog_len v;
    buffer_aligned : mode mod 8=0;
    buffer_vm : mode+16<=a \/ a+VSIZE<=mode;
    buffer_payload : mode+16<=mv_prog v \/ mv_prog v+mv_prog_len v<=mode;
    buffer_stack : mode+16<=lo \/ sp<=mode;
    vm_stack : a+VSIZE<=lo \/ sp<=a;
    stack_room : lo+16<=sp;
    input_image : AddrAUS.img_hi<=a;
    buffer_image : AddrAUS.img_hi<=mode;
    stack_image : AddrAUS.img_hi<=sp-16;
    payload_stack : mv_prog v+mv_prog_len v<=lo
  }.
  Variable m0:word->option byte.
  Record state (pc:Z) (bytes:list byte) (m:word->option byte) : Prop := State {
    cursor : mv_pc v<=pc<=mv_frame_end v;
    capacity : Z.of_nat (length bytes)=16;
    vm_cells : VAT segs m a (set_pc v pc);
    memory : mem_inv segs m;
    program : u8ro segs m (mv_prog v) payload;
    vm_clear : shz0 segs m a VSIZE;
    program_clear : shz segs m (mv_prog v) (mv_prog_len v);
    stack : stk segs m lo sp;
    buffer : u8arr segs m mode bytes;
    frame : munch writes m0 m;
    monotone : wmono segs m0 m
  }.

  Lemma shadow_length t n k : 0<=t -> 0<n -> length (shz_bytes t n k)=nshz t n.
  Proof.
    intros low positive. pose proof (nshz_pos t n low positive).
    unfold shz_bytes;rewrite length_app,repeat_length;cbn [length];lia.
  Qed.

  Lemma shadow_other x n y : amem_rng x n -> 0<=y<2^47 ->
    ~ (x<=shadow_of y<x+n).
  Proof.
    intros area positive. rewrite shadow_of_div. unfold amem_rng,SHB,HIGHMEM_LO in *.
    Z.div_mod_to_equations;lia.
  Qed.

  Lemma outside_shadow y : layout -> 0<=y<2^47 -> outside writes (shadow_of y).
  Proof.
    intros L pos. pose proof (shadow_other _ _ y (input_area L) pos) as vm.
    pose proof (shadow_other _ _ y (call_area L) pos) as frame.
    pose proof (shadow_other _ _ y (buffer_area L) pos) as buf.
    unfold writes,VSIZE in *. cbn [outside]. intuition lia.
  Qed.

  Lemma globals pc bytes m : layout -> glob_shzSAU m0 -> state pc bytes m -> glob_shzSAU m.
  Proof.
    intros L tab S. eapply (GlobShzTopSAU.glob_shzSAU_magree (outside writes) m0 m).
    - intros x ordinary out. split;[apply (frame _ _ _ S);rewrite wa_unsigned by lia;exact out|apply (monotone _ _ _ S)].
    - intros x (y & valid & ->). replace (AsanEmbed.shad y) with (shadow_of y) by (unfold shadow_of,AsanEmbed.shad,SHB,AsanEmbed.ASHOFF;lia). apply outside_shadow;assumption.
    - exact tab.
  Qed.

  Lemma shadow_base pc bytes m : layout -> shbase_ok segs m0 -> state pc bytes m -> shbase_ok segs m.
  Proof.
    intros L (got & variable) S. pose proof (frame _ _ _ S) as wr. pose proof (monotone _ _ _ S) as wm.
    pose proof (input_image L). pose proof (buffer_image L). pose proof (stack_image L). clear L. unfold writes in wr. unfold shbase_ok. split.
    all: eapply rw_cells_transport;[eassumption|exact wr|exact wm|];
      cbn [disjoint_from cells_size csize];unfold A_SHGOT,A_SHVAR,VSIZE in *;intuition lia.
  Qed.

  Lemma buffer_shadow R pc bytes m i : layout -> state pc bytes m -> 0<=i<=7 ->
    rng R (shadow_of mode) 1 -> bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0] ->
    rng R (shadow_of (mode+i)) 1 /\ ov_read_bytes segs m (wa (shadow_of (mode+i))) 1=Some [Z_to_bv 8 0].
  Proof.
    intros L S index shade initial.
    assert (dest:0<=mode<2^47) by (pose proof (buffer_area L);unfold amem_rng,SHB,HIGHMEM_LO in *;lia).
    assert (same:shadow_of (mode+i)=shadow_of mode) by
      (pose proof (buffer_aligned L);rewrite !shadow_of_div;Z.div_mod_to_equations;lia).
    rewrite same. split;[exact shade|].
    assert (keep:disjoint_from writes (shadow_of mode) 1).
    { pose proof (outside_shadow mode L dest). unfold writes in *. cbn [outside disjoint_from] in *. intuition lia. }
    pose proof (bytes_at_transport segs writes m0 m _ _ initial (frame _ _ _ S) keep) as now.
    eapply (u8ro_read segs m _ _ 0 _ _ now);[reflexivity|lia|rewrite Z.add_0_r;reflexivity].
  Qed.

  Lemma after_read pc bytes m q m' :
    layout -> state pc bytes m -> pc<=q<=mv_frame_end v ->
    VAT segs m' a (set_pc v q) -> mem_inv segs m' -> u8ro segs m' (mv_prog v) payload ->
    shz0 segs m' a VSIZE -> shz segs m' (mv_prog v) (mv_prog_len v) -> stk segs m' lo sp ->
    munch input_writes m m' -> wmono segs m m' -> state q bytes m'.
  Proof.
    intros L S ix vm inv data clearv protect stk' change mono. destruct S. destruct L.
    constructor;try assumption;try lia.
    - eapply u8arr_transport;[eassumption|exact change|exact mono|]. unfold input_writes,VSIZE in *;cbn [disjoint_from];intuition lia.
    - eapply munch_trans;[eassumption|eapply munch_weaken;[|exact change]].
      unfold sub_fp,input_writes,writes;cbn [outside];tauto.
    - eapply wmono_trans;eassumption.
  Qed.

  Lemma after_write pc pre old rest b m m' i :
    layout -> state pc (pre++old::rest) m -> i=Z.of_nat (length pre) -> 0<=i<=7 ->
    u8arr segs m' mode (pre++b::rest) -> mem_inv segs m' ->
    munch [(mode+i,mode+i+1)] m m' -> wmono segs m m' -> state pc (pre++b::rest) m'.
  Proof.
    intros L S offset idx bs inv change mono. destruct S. destruct L.
    assert (len:Z.of_nat (length payload)=mv_prog_len v) by (destruct input_pre0 as (_ & _ & _ & _ & H & _);exact H).
    assert (clear:forall data n,amem_rng data n -> 0<n ->
      disjoint_from [(mode+i,mode+i+1)] (shadow_of data) (Z.of_nat (nshz data n))).
    { intros data n area positive. cbn [disjoint_from]. split;[|exact I].
      assert (low:0<=data) by (unfold amem_rng,SHB,HIGHMEM_LO in area;lia).
      clear - area buffer_area0 positive idx low. rewrite nshz_val by lia. rewrite shadow_of_div. unfold amem_rng,VSIZE,SHB,HIGHMEM_LO in *.
      Z.div_mod_to_equations;lia. }
    constructor;try assumption.
    - rewrite length_app in capacity0 |- *. cbn [length] in *;lia.
    - unfold VAT in *. eapply rw_cells_transport;[eassumption|exact change|exact mono|].
      rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE in *;intuition lia.
    - eapply u8ro_transport;[eassumption|exact change|]. cbn [disjoint_from]. intuition lia.
    - unfold shz0 in *. eapply u8ro_transport;[eassumption|exact change|]. rewrite repeat_length;apply clear;[assumption|unfold VSIZE;lia].
    - destruct program_clear0 as (k & ok & sh). exists k. split;[exact ok|].
      eapply u8ro_transport;[exact sh|exact change|]. rewrite shadow_length by
        (unfold amem_rng,SHB,HIGHMEM_LO in payload_area0;lia). apply clear;assumption.
    - eapply stk_transport_disjoint;[eassumption|exact change|exact mono|]. cbn [disjoint_from]. intuition lia.
    - eapply munch_trans;[eassumption|eapply munch_weaken;[|exact change]]. unfold writes,sub_fp;cbn [outside];intros;intuition lia.
    - eapply wmono_trans;eassumption.
  Qed.

  Lemma start bytes :
    layout -> Z.of_nat (length bytes)=16 -> VAT segs m0 a v -> mem_inv segs m0 ->
    u8ro segs m0 (mv_prog v) payload -> shz0 segs m0 a VSIZE -> shz segs m0 (mv_prog v) (mv_prog_len v) ->
    stk segs m0 lo sp -> u8arr segs m0 mode bytes -> state (mv_pc v) bytes m0.
  Proof.
    intros L capacity vm inv prog clear protected stack buf. constructor;try assumption.
    - pose proof (input_pre L) as (_ & _ & _ & _ & _ & bound & _);lia.
    - apply munch_refl.
    - apply wmono_refl.
  Qed.

  Lemma kept_shadow pc bytes m y b : layout -> state pc bytes m -> 0<=y<2^47 ->
    bytes_at segs m0 (shadow_of y) [b] -> bytes_at segs m (shadow_of y) [b].
  Proof.
    intros L S low initial. eapply bytes_at_transport;[exact initial|exact (frame _ _ _ S)|].
    pose proof (outside_shadow y L low). unfold writes in *. cbn [disjoint_from outside Z.of_nat length] in *. intuition lia.
  Qed.

  Variable rw:Z.
  Definition all_writes := writes++[(rw,rw+4)].
  Record scalar_layout : Prop := Scalar {
    rw_area : amem_rng rw 4;
    rw_multi : rw mod 4=0;
    rw_buf : mode+16<=rw \/ rw+4<=mode;
    rw_vm : rw+4<=a \/ a+VSIZE<=rw;
    rw_stack : rw+4<=lo \/ sp<=rw
  }.
  Record output (q:Z) (buf:list byte) (val:word) (m:word->option byte) : Prop := Output {
    out_vm : VAT segs m a (set_pc v q);
    out_buf : u8arr segs m mode buf;
    out_word : rw_cells segs m rw [C4 val];
    out_stack : stk segs m lo sp;
    out_writes : munch all_writes m0 m;
    out_mono : wmono segs m0 m;
    out_memory : mem_inv segs m
  }.

  Lemma kept_scalar pc buf m old : layout -> scalar_layout -> state pc buf m -> rw_cells segs m0 rw [C4 old] ->
    rw_cells segs m rw [C4 old].
  Proof.
    intros L [area aligned sep_buf sep_vm sep_stack] S word.
    pose proof (stack_room L). eapply rw_cells_transport;[exact word|exact (frame _ _ _ S)|exact (monotone _ _ _ S)|].
    unfold writes,VSIZE in *. cbn [disjoint_from csize cells_size]. intuition lia.
  Qed.

  Lemma finish pc buf m bytes val m' :
    layout -> scalar_layout -> state pc buf m ->
    u8arr segs m' mode bytes -> rw_cells segs m' rw [C4 val] ->
    munch [(mode,mode+16);(rw,rw+4)] m m' -> wmono segs m m' -> mem_inv segs m' -> output pc bytes val m'.
  Proof.
    intros L [area aligned sep_buf sep_vm sep_stack] S final scalar change wm inv.
    pose proof (buffer_vm L). pose proof (buffer_stack L).
    constructor;try assumption.
    - unfold VAT. eapply rw_cells_transport;[exact (vm_cells _ _ _ S)|exact change|exact wm|].
      rewrite vcells_size. cbn [disjoint_from]. intuition lia.
    - eapply stk_transport_disjoint;[exact (stack _ _ _ S)|exact change|exact wm|]. cbn [disjoint_from];intuition lia.
    - eapply munch_trans.
      + eapply munch_weaken;[|exact (frame _ _ _ S)]. unfold sub_fp,all_writes,writes. cbn [app outside];tauto.
      + eapply munch_weaken;[|exact change]. unfold sub_fp,all_writes,writes. cbn [app outside];tauto.
    - eapply wmono_trans;[exact (monotone _ _ _ S)|exact wm].
  Qed.
End Frame.
