(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU.
Import ListNotations.
Open Scope Z_scope.
#[local] Notation wz z := (Z_to_bv 64 z).
#[local] Notation mem := (word -> option byte) (only parsing).

 
Lemma skh_have : forall g, gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma skh_next : forall g, gz_next (GzReadM.gz_skip_have_m g) = gz_next g + Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma skh_pos : forall g, gz_pos (GzReadM.gz_skip_have_m g) = SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)).
Proof. reflexivity. Qed.
Lemma skh_skip : forall g, gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g).
Proof. reflexivity. Qed.
Lemma skh_strm : forall g, gz_strm (GzReadM.gz_skip_have_m g) = gz_strm g.
Proof. reflexivity. Qed.
Lemma skh_mode : forall g, gz_mode (GzReadM.gz_skip_have_m g) = gz_mode g.
Proof. reflexivity. Qed.
Lemma skh_fd : forall g, gz_fd (GzReadM.gz_skip_have_m g) = gz_fd g.
Proof. reflexivity. Qed.
Lemma skh_size : forall g, gz_size (GzReadM.gz_skip_have_m g) = gz_size g.
Proof. reflexivity. Qed.
Lemma skh_want : forall g, gz_want (GzReadM.gz_skip_have_m g) = gz_want g.
Proof. reflexivity. Qed.
Lemma skh_direct : forall g, gz_direct (GzReadM.gz_skip_have_m g) = gz_direct g.
Proof. reflexivity. Qed.
Lemma skh_junk : forall g, gz_junk (GzReadM.gz_skip_have_m g) = gz_junk g.
Proof. reflexivity. Qed.
Lemma skh_how : forall g, gz_how (GzReadM.gz_skip_have_m g) = gz_how g.
Proof. reflexivity. Qed.
Lemma skh_again : forall g, gz_again (GzReadM.gz_skip_have_m g) = gz_again g.
Proof. reflexivity. Qed.
Lemma skh_start : forall g, gz_start (GzReadM.gz_skip_have_m g) = gz_start g.
Proof. reflexivity. Qed.
Lemma skh_eof : forall g, gz_eof (GzReadM.gz_skip_have_m g) = gz_eof g.
Proof. reflexivity. Qed.
Lemma skh_past : forall g, gz_past (GzReadM.gz_skip_have_m g) = gz_past g.
Proof. reflexivity. Qed.
Lemma skh_level : forall g, gz_level (GzReadM.gz_skip_have_m g) = gz_level g.
Proof. reflexivity. Qed.
Lemma skh_strategy : forall g, gz_strategy (GzReadM.gz_skip_have_m g) = gz_strategy g.
Proof. reflexivity. Qed.
Lemma skh_err : forall g, gz_err (GzReadM.gz_skip_have_m g) = gz_err g.
Proof. reflexivity. Qed.
Lemma skh_next_in : forall g, gz_next_in (GzReadM.gz_skip_have_m g) = gz_next_in g.
Proof. reflexivity. Qed.
Lemma skh_avail_in : forall g, gz_avail_in (GzReadM.gz_skip_have_m g) = gz_avail_in g.
Proof. reflexivity. Qed.
Lemma skh_next_out : forall g, gz_next_out (GzReadM.gz_skip_have_m g) = gz_next_out g.
Proof. reflexivity. Qed.
Lemma skh_avail_out : forall g, gz_avail_out (GzReadM.gz_skip_have_m g) = gz_avail_out g.
Proof. reflexivity. Qed.
Ltac skh_rw := rewrite ?skh_have, skh_next, skh_pos, skh_skip, skh_strm, skh_mode, skh_fd, skh_size, skh_want, skh_direct, skh_junk, skh_how, skh_again, skh_start, skh_eof, skh_past, skh_level, skh_strategy, skh_err, skh_next_in, skh_avail_in, skh_next_out, skh_avail_out.

 
Lemma skh_list : forall g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n,
  GzStateP.gz_rd g = true -> n = Z.min (gz_have g) (gz_skip g) -> SysState.s64 (gz_pos g + n) = gz_pos g + n ->
  GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + n) st jk hw ef rs fn ni no ao
    pad1 pad2 zr1 zr2
  = [GzStateP.c4 (gz_have g - n); CB 4 pad1; GzStateP.c8 (oa + gz_next g + n); GzStateP.c8 (gz_pos g + n);
     GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g); GzStateP.c4 (gz_want g);
     GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 (gz_direct g); GzStateP.c4 (gz_junk g); GzStateP.c4 (gz_how g);
     GzStateP.c4 (gz_again g); GzStateP.c8 (gz_start g); GzStateP.c4 (gz_eof g); GzStateP.c4 (gz_past g);
     GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g); GzStateP.c4 rs; GzStateP.c4 fn;
     GzStateP.c8 (gz_skip g - n); GzStateP.c4 (gz_err g); CB 4 pad2; GzStateP.c8 ma]
    ++ GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
         (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
         (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2.
Proof.
  intros g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n RD En Es.
  unfold GzStateP.gz_cells, GzReadBridgeU.zs_cur, GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def,
    GzStateP.gz_bufs.
  skh_rw. rewrite <- En, Es. unfold GzStateP.gz_rd in RD. rewrite RD. unfold GzStateP.pick. cbn [negb app].
  replace (if 0 <? gz_have g - n then oa + (gz_next g + n) else oa + gz_next g + n) with (oa + gz_next g + n)
    by (destruct (0 <? gz_have g - n); lia).
  reflexivity.
Qed.

 
Lemma skh_cells : forall (m : mem) p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n,
  GzStateP.gz_rd g = true -> length pad1 = 4%nat -> length pad2 = 4%nat ->
  n = Z.min (gz_have g) (gz_skip g) -> SysState.s64 (gz_pos g + n) = gz_pos g + n ->
  rw_cells psegsUS m p
    (RehostTac.gz_head (gz_have g - n) (oa + gz_next g + n) (gz_pos g + n) (gz_mode g) (gz_fd g) pa (gz_size g)
       (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs
       (gz_skip g - n) 0 (gz_err g) ma (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn))) ->
  rw_cells psegsUS m (p + 136)
    (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
       (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
  rw_cells psegsUS m p
    (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + n) st jk hw ef rs fn ni no ao
       pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n RD L1 L2 En Es H1 H2.
  pose proof (GzReadBridgeU.gz_cells_unview m p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (gz_junk g) (gz_again g) fn
                pad1 pad2 _ L1 L2 H1 H2) as H.
  rewrite (skh_list g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n RD En Es). exact H.
Qed.

Section SkhRep.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  

  Lemma skh_rep : forall (m m' : mem) L p g (pa ma ia oa st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    GzStateP.gz_rd g = true -> 0 < gz_have g -> 0 <= gz_skip g ->
    SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + Z.min (gz_have g) (gz_skip g) ->
    gz_ranges (GzReadM.gz_skip_have_m g) ->
    Frame.wmono psegsUS m m' ->
    (forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> ~ GzStateP.gz_state_w p a ->
       m' (wa a) = m (wa a)) ->
    let n := Z.min (gz_have g) (gz_skip g) in
    rw_cells psegsUS m' p
      (RehostTac.gz_head (gz_have g - n) (oa + gz_next g + n) (gz_pos g + n) (gz_mode g) (gz_fd g) pa (gz_size g)
         (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g)
         (gz_strategy g) rs (gz_skip g - n) 0 (gz_err g) ma
         (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn))) ->
    rw_cells psegsUS m' (p + 136)
      (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
         (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
         (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2) ->
    GzStateP.gzrep psegsUS gz_defrep gz_infrep m' L p (GzReadM.gz_skip_have_m g).
  Proof using FDH FIH.
    intros m m' L p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Hrest L1 L2 L3 L4 RD Hh Hsk Es Hrg
      WM AG n C1 C2.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3 & q4
                       & _ & _ & _ & _ & _ & _ & _ & _ & Hbf & Hmd & _).
    pose proof (skh_cells m' p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 n
                  RD L1 L2 eq_refl Es C1 C2) as C.
    assert (SB : GzStateRebuildP.gz_same_blocks g (GzReadM.gz_skip_have_m g)).
    { unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity. }
    assert (RS : GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p (GzReadM.gz_skip_have_m g) pa ma ia oa).
    { apply (GzStateP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m L p g _ pa ma ia oa Hrest);
        try reflexivity.
      unfold GzStateP.gz_win_in, gz_out_live. rewrite skh_mode, skh_have, skh_next.
      unfold GzStateP.gz_rd in RD. rewrite RD. fold n.
      replace (0 <? gz_have g) with true by (symmetry; apply Z.ltb_lt; exact Hh).
      pose proof (Z.le_min_l (gz_have g) (gz_skip g)) as Mn.
      pose proof (Z.min_glb (gz_have g) (gz_skip g) 0 (Z.lt_le_incl _ _ Hh) Hsk) as Mn0.
      fold n in Mn, Mn0.
      destruct (0 <? gz_have g - n) eqn:E;
        [right; cbn [fst snd]; apply Z.ltb_lt in E; clear - Mn Mn0 E; clearbody n; repeat split; lia
        | left; reflexivity]. }
    apply (GzStateRebuildP.gzrep_rebuild psegsUS gz_defrep gz_infrep m m' L p g _ pa ma ia oa (oa + gz_next g + n)
             st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep SB RS Hrg); assumption.
  Qed.
End SkhRep.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Open Scope Z_scope.

 
Ltac liac :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | context [rw_cells] => clear H
             | context [GzStateP.gzrep] => clear H
             | context [GzStateP.gzrest] => clear H
             | context [evt] => clear H
             | context [Frame.munch] => clear H
             | context [Frame.wmono] => clear H
             | context [mem_inv] => clear H
             | context [GzStateP.gz_blks_fp] => clear H
             | context [MS] => clear H
             end
         end; lia.

 
Lemma sk_cells_above : forall (m m' : mem) (p q A : Z) (cs : list cell),
  Frame.munch [(p, q)] m m' -> Frame.wmono psegsUS m m' -> rw_cells psegsUS m A cs -> q <= A ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' p q A cs MU WM H HA.
  pose proof (rw_cells_bound psegsUS _ _ _ H) as [B0 B1].
  apply (GzStateP.rw_cells_agree psegsUS m m' A cs H WM).
  intros a Ha. apply MU. hnf. split; [| exact I].
  rewrite wa_unsigned by lia. lia.
Qed.

 
Lemma sk_view : forall gz_defrep gz_infrep (m : mem) L p g,
  GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GzStateP.gz_rd g = true ->
  exists (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
    /\ rw_cells psegsUS m p
         (RehostTac.gz_head (gz_have g) (if GzStateP.gz_next_live g then oa + gz_next g else nx) (gz_pos g) (gz_mode g)
            (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g)
            (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
            (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))
    /\ rw_cells psegsUS m (p + 136)
         (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
            (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
            (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2).
Proof.
  intros gz_defrep gz_infrep m L p g Hrep RD.
  destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & _ & Hc & L1 & L2 & L3 & L4 & _ & Hrest & _ & _ & _).
  destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
    as [H1 H2].
  unfold GzReadBridgeU.rd_head, GzStateP.pick in H1. rewrite RD in H1. cbn [negb] in H1.
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  exact (conj Hrest (conj L1 (conj L2 (conj L3 (conj L4 (conj H1 H2)))))).
Qed.

Section SkLoopTurns.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  #[local] Notation gzrepU := (GzStateP.gzrep psegsUS gz_defrep gz_infrep).

   
  Lemma skl_more : forall (Q : machine_state -> Prop) (m : mem) L p g lo
      (ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    gzrepU m L p g -> GzStateP.gz_rd g = true ->
    0 < gz_have g < 2 ^ 31 -> gz_have g < gz_skip g < 2 ^ 63 ->
    - 2 ^ 63 <= gz_pos g -> gz_pos g + gz_have g < 2 ^ 63 ->
    SysState.s64 (gz_pos g + gz_have g) = gz_pos g + gz_have g ->
    gz_ranges (GzReadM.gz_skip_have_m g) ->
    (forall pa ma ia oa, GzStateP.gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa ->
       0 < oa + gz_next g /\ oa + gz_next g + gz_have g < 2 ^ 63) ->
    (forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> 0 <= a < 2 ^ 64) ->
    0 < p -> p mod 8 = 0 -> p + 248 <= lo -> AddrUS.img_hi <= lo ->
    (exists j, rw_cells psegsUS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]) ->
    lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2 ^ 63 -> mem_inv psegsUS m ->
    (forall (u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 : word) (m' : mem),
       Frame.munch [(p, p + 136)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
       gzrepU m' L p (GzReadM.gz_skip_have_m g) ->
       (exists j, rw_cells psegsUS m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]) ->
       evt psegsUS Q (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp u0 u1 u2 (wz p) (wz (-1)) v0 v1 v2 v3 v4 v5 v6 v7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                        F (wz GzSkipWalkU.PC_GSK_LOOP) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz p) (wz (-1)) a0 a1 a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz GzSkipWalkU.PC_GSK_LOOP) fc None m (seg_rom psegsUS)).
  Proof using FDH FIH.
    intros Q m L p g lo ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc Hrep RD Hh Hhs Hp0 Hp1 Es Hrg HO HFP HP0 HP8 HPlo Hlo FR LO SP MI K.
    destruct (sk_view gz_defrep gz_infrep m L p g Hrep RD)
      as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
          & Hrest & L1 & L2 & L3 & L4 & H1 & H2).
    destruct (HO pa ma ia oa Hrest) as [HO0 HO1].
    assert (NL : GzStateP.gz_next_live g = true).
    { unfold GzStateP.gz_next_live. rewrite RD. apply Z.ltb_lt. liac. }
    rewrite NL in H1.
    assert (Mn : Z.min (gz_have g) (gz_skip g) = gz_have g) by liac.
    eapply evt_cut.
    { eapply (GzSkipWalkU.gsk_have_more p lo); try eassumption; try liac. }
    intros ms' (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m' & E & FR' & H1' & MU & WM & MI')
      ; subst ms'.
    apply (K u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 m' MU WM MI'); [| exact FR'].
    assert (C2 : rw_cells psegsUS m' (p + 136)
         (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
            (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
            (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
    { apply (sk_cells_above m m' p (p + 136) (p + 136) _ MU WM H2). liac. }
    apply (skh_rep gz_defrep gz_infrep FDH FIH m m' L p g pa ma ia oa st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
             Hrep Hrest L1 L2 L3 L4 RD ltac:(liac) ltac:(liac)); try assumption.
    - rewrite Mn. exact Es.
    - intros a Hfp Hw. pose proof (HFP a Hfp) as Ha. apply MU. cbv beta iota delta [Frame.outside]. rewrite wa_unsigned by liac.
      split; [unfold GzStateP.gz_state_w in Hw; liac| exact I].
    - cbv zeta. rewrite Mn. exact H1'.
  Qed.
End SkLoopTurns.
