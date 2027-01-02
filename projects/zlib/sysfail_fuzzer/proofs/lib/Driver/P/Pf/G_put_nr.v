(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP AddrPS GzPutStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFwriteWalkP GzPutcWalkP G_gzrep_fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

About GzPutStmtPS.gzput_post.
About GzPutStmtPS.gzfwrite_z.
About GzPutStmtPS.gzputc_z.

Lemma put_nr_implM : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt DPSImg.psegsS (Q (r, d) st) ms ->
  implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free DPSImg.psegsS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM DPSImg.psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

Lemma gzrep_bounds : forall gz_defrep gz_infrep m L p g,
  gzrep DPSImg.psegsS gz_defrep gz_infrep m L p g -> 0 <= p /\ p + 248 <= 2^64.
Proof.
  intros gz_defrep gz_infrep m L p g H.
  destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                 _ & RW & L1 & L2 & L3 & L4 & _).
  pose proof (rw_cells_bound _ _ _ _ RW) as B.
  unfold gz_cells, c4, c8 in B. cbn [cells_size csize] in B.
  cbn in B. lia.
Qed.

Section PutNr.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.

  Lemma put_nr_post : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop),
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra sp tp fc lo B ->
    GzCallP.gz_call_post DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo
      m st d m LBL fc B.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X Hpre.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & _ & (HSYS & HSTK & _ & HMI & _) & (HERR & _) & HSCH & _ & HBRK).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    exact (conj (conj HMI (conj HSTK (conj HAUX (conj HR (conj HL (conj (RPRES_REFL _ _ _ _) (conj HSYS (conj HERR
                  (conj HSCH (fun k Hk => or_introl Hk))))))))))
                (conj (conj HFRM HBRK) (conj HND HIDS))).
  Qed.

  Lemma gzfwrite_nr : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf size nitems : Z) (src : list Z) (D TICKS lo B : Z),
    GzPut_m.gz_guard_w g = false ->
    bv_unsigned a3 = p ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra sp tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzfwrite_z g buf src size nitems d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzfwrite) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until B. intros HG Ha3 Hrep Hheap Hw Hr Hpre.
    assert (A3 : a3 = Z_to_bv 64 p) by (rewrite <- Ha3; symmetry; apply Z_to_bv_bv_unsigned). subst a3.
    apply put_nr_implM with (r := (0, g)).
    { cbv beta. unfold GzPut_m.gzfwrite_m. rewrite HG. reflexivity. }
    pose proof (gzrep_bounds _ _ _ _ _ _ Hrep) as (P0 & PB).
    destruct (G_gzrep_fields.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    assert (HPOST : forall a4' a5' : word,
      evt DPSImg.psegsS
        (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m ((0, g), d) st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 (Z_to_bv 64 p) a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DPSImg.psegsS))).
    { intros a4' a5'. apply evt_done. unfold GzPutStmtPS.gzput_post. cbv beta iota.
      exists t0, t1, t2, a1, a2, (Z_to_bv 64 p), a4', a5', a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
      split; [reflexivity |]. split; [exact (put_nr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre) |].
      split; [intros x e k _ _ Hk; exact (BIN _ _ _ _ Hk) |].
      exact (conj Hrep (conj Hheap (conj Hw Hr))). }
    destruct (Z.eq_dec p 0) as [Z0 | NZ].
    {
      subst p. apply GzFwriteWalkP.fw_null. apply HPOST. }
    assert (P1 : 0 < p) by lia.
    unfold GzPut_m.gz_guard_w in HG.
    destruct (gz_mode g =? GZ_WRITE) eqn:MW.
    -
      apply Z.eqb_eq in MW. cbn [andb] in HG. apply orb_false_iff in HG. destruct HG as (HE & HA).
      apply Z.eqb_neq in HE. rewrite negb_false_iff, Z.eqb_eq in HA.
      rewrite MW in CM. rewrite HA in CA. unfold GZ_WRITE in CM. unfold Z_OK in HE.
      apply (GzFwriteWalkP.fw_errE _ p (gz_err g)); try assumption; try lia.
      all: first [apply HPOST | (unfold GZ_WRITE in *; assumption) | lia].
    -
      apply Z.eqb_neq in MW.
      apply (GzFwriteWalkP.fw_mode _ p (gz_mode g)); try assumption; try lia.
      all: first [apply HPOST | (unfold GZ_WRITE in *; assumption) | lia].
  Qed.

  Lemma gzputc_nr_mode : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p c : Z) (g : gzst)
      (a D TICKS lo B : Z),
    gz_mode g <> GZ_WRITE ->
    bv_unsigned a0 = p ->
    gzrep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
    (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ GzCallP.gz_whinv DPSImg.psegsS m (bmapS (DState.d_blocks d) LBL) p g) ->
    (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g) ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS AddrPS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d
      LB LBL ra sp tp fc lo B ->
    implM DPSImg.psegsS (GzPutStmtPS.gzputc_z g a c d) st
      (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzputc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until B. intros HM Ha0 Hrep Hheap Hw Hr Hpre.
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    apply put_nr_implM with (r := (-1, g)).
    { cbv beta. unfold GzPut_m.gzputc_m, GzPut_m.gz_guard_w.
      replace (gz_mode g =? GZ_WRITE) with false by (symmetry; apply Z.eqb_neq; exact HM). reflexivity. }
    pose proof (gzrep_bounds _ _ _ _ _ _ Hrep) as (P0 & PB).
    destruct (G_gzrep_fields.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32 in RG.
    assert (HPOST : forall a3' a4' : word,
      evt DPSImg.psegsS
        (GzPutStmtPS.gzput_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d LB LBL lo p B g m ((-1, g), d) st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 (Z_to_bv 64 (-1)) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DPSImg.psegsS))).
    { intros a3' a4'. apply evt_done. unfold GzPutStmtPS.gzput_post. cbv beta iota.
      exists t0, t1, t2, a1, (Z_to_bv 64 (-1)), a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
      split; [reflexivity |]. split; [exact (put_nr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre) |].
      split; [intros x e k _ _ Hk; exact (BIN _ _ _ _ Hk) |].
      exact (conj Hrep (conj Hheap (conj Hw Hr))). }
    destruct (Z.eq_dec p 0) as [Z0 | NZ].
    {
      subst p. apply GzPutcWalkP.putc_null. apply HPOST. }
    assert (P1 : 0 < p) by lia.
    apply (GzPutcWalkP.putc_mode _ p (gz_mode g)); try assumption; try lia.
    all: first [apply HPOST | (unfold GZ_WRITE in *; assumption) | lia].
  Qed.
End PutNr.
