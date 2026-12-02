(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadConsumeA BufferNativeCopyA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module F := GzipReadFrameA.

Section Transfer.
  Context {rc : runConstT}.
  Variable rng : ExecF.footprint.
  Variables p sp lo dest cursor pos have got err : Z.
  Variables (n : nat) (bs junk : list byte).
  Local Notation len := (Z.of_nat n).
  Local Notation csp := (sp-272).
  Variables (m : word -> option byte) (j0 j8 j56 : list byte).
  Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Local Notation saved := (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

  Definition copy_pre_at (stack_pointer:Z) : Prop :=
    bytes_at psegsAS m cursor bs /\ length bs=n /\ rw_cells psegsAS m dest [CB n junk] /\
    shz psegsAS m cursor len /\ shz psegsAS m dest len /\
    Callee6a.asan_win m cursor len /\ Callee6a.asan_win m dest len /\ RtCellsA.rt_cellsA m /\
    stk_shz0 psegsAS m stack_pointer 4096 /\ MemRel.mapped m (stack_pointer-4096) 4096 /\
    ExecF.rng rng (stack_pointer-4096) 4096 /\ ExecF.rng rng cursor len /\ ExecF.rng rng dest len /\
    CalleeF6a.win_shad_rng rng cursor len /\ CalleeF6a.win_shad_rng rng dest len.

  Definition copy_pre := copy_pre_at csp.

  Definition separation : Prop :=
    amem_rng dest len /\ 0 <= cursor /\ cursor+len < 2^64 /\
    (dest+len <= cursor \/ cursor+len <= dest) /\ (dest+len<=p \/ p+248<=dest) /\
    (dest+len <= csp-4096 \/ sp <= dest) /\ (cursor+len <= csp-4096 \/ csp <= cursor) /\
    (p+248 <= csp-4096 \/ sp <= p) /\ HIGHMEM_LO <= csp-4096.

  Lemma copy_to_update (request:word) gp tp t0 t1 t2 u3 u4 u5 u6 u7 t3 t4 t5 t6 regs fc :
    F.grd_st_preA p m rng sp lo saved -> copy_pre -> separation -> 0<len ->
    ExecF.evtF psegsAS rng
      (fun ms => exists v0 v1 v2 w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 m1,
        ms = F.grd_ms2A (AddrAS.f_gz_read+936) p request (wz dest) (wz len) request (wz got) (wz len)
          (wz (AddrAS.f_gz_read+936)) gp tp v0 v1 v2 (wz dest) w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 regs fc m1 sp /\
        F.grd_st_preA p m1 rng sp lo saved /\ rw_cells psegsAS m1 dest [CB n bs] /\
        munch [(dest,dest+len);(csp-4096,csp)] m m1 /\ wmono psegsAS m m1 /\
        (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> rw_cells psegsAS m a cs -> rw_cells psegsAS m1 a cs))
      (F.grd_ms2A AddrAS.f___asan_memcpy p request (wz dest) (wz len) request (wz got) (wz len)
        (wz (AddrAS.f_gz_read+936)) gp tp t0 t1 t2 (wz dest) (wz cursor) (wz len) u3 u4 u5 u6 u7
        t3 t4 t5 t6 regs fc m sp).
  Proof.
    intros (block & (fr & stack & inv & geo & area) & apart & fields)
      (src & size & dst & ss & ds & sw & dw & rt & sz & mapped & sfp & rsrc & rdst & sarea & darea)
      (app & c0 & cmax & sep & handle & dst_room & src_room & handle_room & high) npos.
    destruct geo as (fits & aligned & splim & high0 & image_lo).
    assert (dst_lim : 0 <= dest /\ dest+len < 2^64) by (unfold amem_rng, SHB, HIGHMEM_LO in app; lia).
    eapply ExecF.evtF_mono.
    - unfold F.grd_ms2A,F.grd_ms0A. eapply BufferNativeCopyA.copy with (junk:=junk) (lo:=lo) (SP:=csp) (bs:=bs) (n:=n) (src:=cursor) (dst:=dest);
        first [reflexivity|exact (proj1 area)|eassumption|lia].
    - intros ms (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m1
          & -> & data_writes & writable & valid & copied & _ & stack1).
      assert (keep_handle : forall a cs, p <= a -> a+Z.of_nat (cells_size cs) <= p+248 ->
                rw_cells psegsAS m a cs -> rw_cells psegsAS m1 a cs).
      { intros a cs low limit cells. eapply rw_cells_transport; [exact cells|exact data_writes|exact writable|].
        clear -low limit handle handle_room. cbn [disjoint_from]. intuition lia. }
      assert (block1 : gz_blkA m1 p).
      { destruct block as (al & sh & addr). eapply gz_blkA_munch with (W:=[(dest,dest+len);(csp-4096,csp)]).
        - unfold amem_rng,HIGHMEM_LO in addr; lia.
        - intros x band. clear -band high app. cbn [outside]. unfold amem_rng in app. intuition lia.
        - exact (conj al (conj sh addr)).
        - exact data_writes. }
      assert (fr1 : rw_cells psegsAS m1 (sp + -272) saved).
      { eapply rw_cells_transport; [exact fr|exact data_writes|exact writable|].
        change (disjoint_from [(dest,dest+len);(csp-4096,csp)] (sp + -272) 272). clear -dst_room. cbn [disjoint_from]. intuition lia. }
      replace (ret_pc (wz (AddrAS.f_gz_read+936))) with (wz (AddrAS.f_gz_read+936)) by (apply bv_eq; vm_compute; reflexivity).
      exists v0,v1,v2,w1,w2,w3,w4,w5,w6,w7,v3,v4,v5,v6,m1. split;[reflexivity|].
      split;[|exact (conj copied (conj data_writes (conj writable keep_handle)))].
      exact (conj block1 (conj (conj fr1 (conj stack1 (conj valid
          (conj (conj fits (conj aligned (conj splim (conj high0 image_lo)))) area)))) (conj apart fields))).
  Qed.

  Lemma copy_and_return gp tp t0 t1 t2 u3 u4 u5 u6 u7 t3 t4 t5 t6 regs fc :
    F.grd_st_preA p m rng sp lo saved -> copy_pre -> separation ->
    rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
    rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
    -2^31 <= err < 2^31 ->
    0 < len -> len <= have < 2^31 ->
    ExecF.evtF psegsAS rng
      (fun ms => exists b0 b1 b2 a1 a2 a3 a4 a5 a6 a7 b3 b4 b5 b6 m',
        ms = MS (mkR ra (wz sp) gp tp b0 b1 b2 s0 s1 (wz (got+len)) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 b3 b4 b5 b6) regs (ret_pc ra) fc None m' (seg_rom psegsAS) /\
        rw_cells psegsAS m' dest [CB n bs] /\ rw_cells psegsAS m' p [C4 (wz (have-len))] /\
        rw_cells psegsAS m' (p+8) [C8 (wz (cursor+len))] /\ rw_cells psegsAS m' (p+16) [C8 (wz (pos+len))] /\
        munch [(dest,dest+len);(csp-4096,csp);(p,p+4);(p+8,p+24)] m m' /\
        wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo sp)
      (F.grd_ms2A AddrAS.f___asan_memcpy p (wz len) (wz dest) (wz len) (wz len) (wz got) (wz len)
        (wz (AddrAS.f_gz_read+936)) gp tp t0 t1 t2 (wz dest) (wz cursor) (wz len) u3 u4 u5 u6 u7
        t3 t4 t5 t6 regs fc m sp).
  Proof.
    intros ready copy apart have0 ptr0 pos0 error_cell error_range npos upper.
    pose proof apart as (_ & _ & _ & _ & handle & _).
    eapply ExecF.evtF_cut.
    - eapply copy_to_update; eassumption.
    - intros ms (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m1
          & -> & ready1 & copied & data_writes & writable & keep_handle).
      eapply ExecF.evtF_mono.
      + eapply GzipReadConsumeA.full with (pos:=pos) (cursor:=cursor) (have:=have) (got:=got) (err:=err)
          (sp:=sp) (lo:=lo) (j0:=j0) (j8:=j8) (j56:=j56);
          first [eassumption|eapply keep_handle; [lia|cbn;lia|eassumption]].
      + intros ms (c1 & c2 & m2 & -> & remaining & pointer & position & step_writes & wr2 & mi2 & stk2).
        exists v0,v1,v2,c1,c2,w3,w4,w5,w6,w7,v3,v4,v5,v6,m2. split; [reflexivity|].
        split; [|split; [exact remaining|split; [exact pointer|split; [exact position|]]]].
        * eapply rw_cells_transport; [exact copied|exact step_writes|exact wr2|].
          cbn [cells_size csize]. rewrite Nat.add_0_r. clear -handle. cbn [disjoint_from]. intuition lia.
        * split.
          { eapply munch_trans; eapply munch_weaken; [|exact data_writes| |exact step_writes];
            intros x away; clear -away; cbn [outside] in *; tauto. }
          exact (conj (wmono_trans _ _ _ _ writable wr2) (conj mi2 stk2)).
  Qed.
End Transfer.

Lemma window_kept m m' addr len :
  wmono psegsAS m m' -> Callee6a.asan_win m addr len -> Callee6a.asan_win m' addr len.
Proof.
  intros writable (region & width & low & high & al & ah & lower & upper & cells).
  split; [exact region|]. split; [exact width|]. exists low,high.
  split; [exact al|]. split; [exact ah|]. split; [exact lower|]. split; [exact upper|].
  exact (wr_at_transport psegsAS _ _ _ _ cells writable).
Qed.

Lemma prepare rng sp dest cursor n bs junk m m' :
  copy_pre rng sp dest cursor n bs junk m ->
  0 < Z.of_nat n -> HIGHMEM_LO <= sp-272-4096 -> sp <= 2^47 ->
  (dest+Z.of_nat n <= sp-272 \/ sp <= dest) -> (cursor+Z.of_nat n <= sp-272 \/ sp <= cursor) ->
  munch [(sp-272,sp)] m m' -> wmono psegsAS m m' ->
  copy_pre rng sp dest cursor n bs junk m'.
Proof.
  intros (bytes & size & dst & ss & ds & sw & dw & rt & sz & mapped & sfp & rsrc & rdst & sarea & darea)
    positive high_limit stack_limit dest_out src_out writes writable.
  assert (outside_shadow : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp-272,sp)] x).
  { intros x band. cbn [outside]. clear -band high_limit; intuition lia. }
  assert (src_limit : 0 <= cursor /\ cursor+Z.of_nat n <= 2^47).
  { destruct sw as [region _]. unfold amem_rng,SHB,HIGHMEM_LO in region. lia. }
  assert (dst_limit : 0 <= dest /\ dest+Z.of_nat n <= 2^47).
  { destruct dw as [region _]. unfold amem_rng,SHB,HIGHMEM_LO in region. lia. }
  split; [eapply bytes_at_transport; [exact bytes|exact writes|rewrite size; cbn [disjoint_from]; tauto]|].
  split; [exact size|].
  split; [eapply rw_cells_transport; [exact dst|exact writes|exact writable|cbn [cells_size csize]; rewrite Nat.add_0_r; cbn [disjoint_from]; tauto]|].
  split; [eapply A_u32.shz_munch; [exact (proj1 src_limit)|exact (proj2 src_limit)|exact positive|exact outside_shadow|exact ss|exact writes]|].
  split; [eapply A_u32.shz_munch; [exact (proj1 dst_limit)|exact (proj2 dst_limit)|exact positive|exact outside_shadow|exact ds|exact writes]|].
  split; [exact (window_kept _ _ _ _ writable sw)|]. split; [exact (window_kept _ _ _ _ writable dw)|].
  split; [eapply A_dkitF.rt_cellsA_munch_lo; [exact rt|exact writes|exact writable|]|].
  { intros x below. cbn [outside]. clear -high_limit below. unfold HIGHMEM_LO in high_limit. intuition lia. }
  split; [eapply A_u32.shz0_munch; [unfold HIGHMEM_LO in high_limit;lia|lia|lia|exact outside_shadow|exact sz|exact writes]|].
  split; [|exact (conj sfp (conj rsrc (conj rdst (conj sarea darea))))].
  intros x range. rewrite writes; [apply mapped;exact range|cbn [outside];clear -range;intuition lia].
Qed.
