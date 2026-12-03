(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeOperandsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Body := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeOperandsAU.
Module Store := Body.Store.
Module Return := Body.Return.
Module Frame := Return.Frame.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation encode := (map (Z_to_bv 8)).
Section Native.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (ctx:actxA) (a mode rw lo sp:Z)
    (v:vmc) (payload:list byte) (prev:word) (k:Z) (buf:list byte).
  Definition frame_write := [(sp,sp+112)].
  Definition writes := frame_write ++ Store.all_writes a mode sp rw.
  Record inputs (m:word->option byte) : Prop := Inputs {
    vm:VAT segs m a v;
    data:u8ro segs m (mv_prog v) payload;
    vm_shadow:shz0 segs m a VSIZE;
    payload_shadow:shz segs m (mv_prog v) (mv_prog_len v);
    buffer:u8arr segs m mode buf;
    scalar:rw_cells segs m rw [C4 prev];
    clear_mode:bytes_at segs m (shadow_of mode) [Z_to_bv 8 0];
    clear_rw:bytes_at segs m (shadow_of rw) [Z_to_bv 8 k];
    base:shbase_ok segs m;
    globals:glob_shzSAU m
  }.
  Record apart : Prop := Apart {
    vm_apart:a+VSIZE<=sp \/ sp+112<=a;
    mode_apart:mode+16<=sp \/ sp+112<=mode;
    rw_apart:rw+4<=sp \/ sp+112<=rw
  }.
  Lemma enter_inputs m m' :
    Store.layout a mode lo sp v payload -> Store.scalar_layout a mode lo sp rw -> apart ->
    ATOP<=lo -> Z.of_nat (length buf)=16 ->
    inputs m -> munch frame_write m m' -> wmono segs m m' -> inputs m'.
  Proof.
    intros L P [av ab ar] high cap [vm data clear protected bytes cell sz sr (got & variable) global] move mono.
    pose proof L as [pre va pa ba sa pos align dv dp ds vs room ai bi si cut].
    pose proof pre as (_ & _ & _ & _ & plen & _).
    pose proof (Store.rw_area _ _ _ _ _ P) as ra.
    assert (floor:HIGHMEM_LO<=sp) by (pose proof (@ATOP_lo rc);unfold HIGHMEM_LO;lia).
    assert (below:forall p n, amem_rng p n -> 0<n ->
      disjoint_from frame_write (shadow_of p) (Z.of_nat (nshz p n))).
    { intros p n area nonempty. clear - area nonempty floor. unfold frame_write;cbn [disjoint_from].
      assert (positive:0<=p) by (unfold amem_rng,SHB,HIGHMEM_LO in area;lia).
      rewrite nshz_val by lia. rewrite shadow_of_div. unfold amem_rng,HIGHMEM_LO,SHB in *.
      Z.div_mod_to_equations;intuition lia. }
    assert (one:forall p, 0<=p<2^47 -> disjoint_from frame_write (shadow_of p) 1).
    { intros p bound. clear - bound floor. unfold frame_write;cbn [disjoint_from]. rewrite shadow_of_div. unfold SHB,HIGHMEM_LO in *.
      Z.div_mod_to_equations;intuition lia. }
    constructor.
    - unfold VAT. eapply rw_cells_transport;[exact vm|exact move|exact mono|]. rewrite vcells_size. clear - av. unfold frame_write;cbn [disjoint_from];intuition.
    - eapply u8ro_transport;[exact data|exact move|]. clear - plen cut room. unfold frame_write;cbn [disjoint_from];intuition lia.
    - unfold shz0 in *. eapply u8ro_transport;[exact clear|exact move|]. rewrite repeat_length;apply below;[exact va|unfold VSIZE;lia].
    - destruct protected as (last & valid & old). exists last;split;[exact valid|].
      eapply u8ro_transport;[exact old|exact move|]. rewrite Store.shadow_length by (unfold amem_rng,HIGHMEM_LO,SHB in pa;lia).
      apply below;assumption.
    - eapply u8arr_transport;[exact bytes|exact move|exact mono|]. clear - ab cap. unfold frame_write;cbn [disjoint_from];intuition lia.
    - eapply rw_cells_transport;[exact cell|exact move|exact mono|]. clear - ar. unfold frame_write;cbn [disjoint_from cells_size csize];intuition lia.
    - eapply bytes_at_transport;[exact sz|exact move|]. apply one;clear - ba;unfold amem_rng,HIGHMEM_LO,SHB in ba;lia.
    - eapply bytes_at_transport;[exact sr|exact move|]. apply one;clear - ra;unfold amem_rng,HIGHMEM_LO,SHB in ra;lia.
    - split; eapply rw_cells_transport;[exact got|exact move|exact mono| |exact variable|exact move|exact mono|];
        clear - floor;unfold frame_write,HIGHMEM_LO in *;cbn [disjoint_from cells_size csize];unfold A_SHGOT,A_SHVAR;intuition lia.
    - eapply (GlobShzTopSAU.glob_shzSAU_magree (outside frame_write) m m').
      + intros x ordinary out. split;[apply move;rewrite wa_unsigned by lia;exact out|apply mono].
      + intros x (y & valid & ->). replace (AsanEmbed.shad y) with (shadow_of y) by (unfold AsanEmbed.shad,shadow_of,AsanEmbed.ASHOFF,SHB;lia).
        pose proof (one y valid) as D. clear - D. unfold frame_write in *. cbn [disjoint_from outside] in *;intuition lia.
      + exact global.
  Qed.
  Record result (m m':word->option byte) (final:Z) (bytes:list byte) (value:word) : Prop := Result {
    final_vm:VAT segs m' a (set_pc v final);
    final_size:Z.of_nat (length bytes)=16;
    final_buffer:u8arr segs m' mode bytes;
    final_scalar:rw_cells segs m' rw [C4 value];
    final_stack:stk segs m' lo (sp+112);
    changed:munch writes m m';
    grows:wmono segs m m';
    valid_memory:mem_inv segs m'
  }.

  Variables (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation returned := (Return.returned R Q sp F fc x3 x4 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).

  Theorem run m :
    Store.layout a mode lo sp v payload -> Store.scalar_layout a mode lo sp rw -> apart ->
    ATOP<=lo -> sp+112<=2^47 -> (sp+112) mod 16=0 ->
    fpA ctx R -> image_range -> rng R lo (sp+112-lo) ->
    rng R a VSIZE -> rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)) ->
    rng R (mv_prog v) (mv_prog_len v) -> rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng R mode 16 -> rng R (shadow_of mode) 1 -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    Z.of_nat (length buf)=16 -> (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) ->
    inputs m -> mem_inv segs m -> stk segs m lo (sp+112) ->
    (forall body final tail m',
       build_mode_siteSU.build_mode_funU (mv_frame_end v) payload (mv_pc v)=(body,ZArmsD.gz_rw body,final) ->
       result m m' final (encode body++Z_to_bv 8 0::tail) (wz (ZArmsD.gz_rw body)) -> returned m') ->
    evtF segs R Q (MS (mkR x1 (wz (sp+112)) x3 x4 x5 x6 x7 x8 x9 (wz a) (wz mode) (wz rw)
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      F (wz AddrAUS.f_build_mode) fc None m (seg_rom segs)).
  Proof.
    intros L scalar split high top align ctx_ok image stack_range vr vs pr ps mr ms rr rs cap ok old inv stack K.
    pose proof (Store.stack_room _ _ _ _ _ _ L) as room.
    assert (frame_rng:rng R sp 112) by (eapply rng_sub;[exact stack_range|lia|lia]).
    assert (stack_rng:rng R lo (sp-lo)) by (eapply rng_sub;[exact stack_range|lia|lia]).
    assert (sep:disjoint_from (Store.all_writes a mode sp rw) sp 112).
    { destruct split as [vm0 mode0 rw0]. clear - vm0 mode0 rw0. unfold Store.all_writes,Store.writes,VSIZE in *. cbn [app disjoint_from];intuition lia. }
    pose proof (Frame.enter R Q (sp+112) lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 (wz a) (wz mode) (wz rw)
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) as enter.
    replace (sp+112-112) with sp in enter by lia. apply enter;try assumption;try lia.
    intros m1 junk moved mono memory small saved.
    destruct (enter_inputs m m1 L scalar split high cap old moved mono) as [vm0 prog cv cp bytes prev0 zero rwsh base0 globals0].
    pose proof (Store.start _ _ _ _ _ _ m1 buf L cap vm0 memory prog cv cp small bytes) as active.
    eapply (Body.complete R Q ctx a mode rw lo sp v payload m1 F fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 L image vr vs pr ps
      high stack_rng
      ctx_ok globals0 mr ms zero base0 buf prev k junk active scalar prev0 rwsh ok rr rs top frame_rng sep saved).
    intros body final tail m' model final_len [vm' buf' rw' inner writes' mono' inv'] full.
    eapply (K body final tail m' model). constructor;try assumption.
    - unfold writes. eapply munch_trans.
      + eapply munch_weaken;[|exact moved]. unfold sub_fp,frame_write,Store.all_writes,Store.writes;cbn [app outside];tauto.
      + eapply munch_weaken;[|exact writes']. unfold sub_fp,frame_write,Store.all_writes,Store.writes;cbn [app outside];tauto.
    - eapply wmono_trans;eassumption.
  Qed.
End Native.
