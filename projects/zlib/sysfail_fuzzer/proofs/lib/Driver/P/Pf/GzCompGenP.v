(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Definition cfr (j : list byte) (s9o s8o s7o s6o s5o s4o s3o s2o s1o s0o rao : word) : list cell :=
  [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao].

 
Lemma comp_epi : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (spe : word) (j : list byte)
    (s9o s8o s7o s6o s5o s4o s3o s2o s1o s0o rao : word) (P : machine_state -> Prop),
  rw_cells psegsS m (bv_unsigned spe + -96) (cfr j s9o s8o s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  stk psegsS m lo (bv_unsigned spe + -96) -> 0 <= lo -> lo + 96 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o s2 a1 a2 a3 a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o s8o s9o s10 s11
                t3 t4 t5 t6)
           F (ret_pc rao) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -96)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_comp + 652)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI HP. unfold cfr in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned spe). zstep. zstep.
  apply evt_done. apply HP. exact ST.
Qed.

 
Lemma comp_after_init : forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (spe : word) (P : machine_state -> Prop),
  -2^63 <= r < 2^63 ->
  (r = -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1))
                        a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gz_comp + 652)) fc None m (seg_rom psegsS))) ->
  (r <> -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r)
                         a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hr HF HO.
  zstep. zstep.
  destruct (Z.eq_dec r (-1)) as [E|E].
  - subst r. brc. apply evt_done. apply HF. reflexivity.
  - br_eq_f K. apply evt_done. apply HO. exact E.
Qed.

 
Lemma comp_to_init : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_size g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (j : list byte),
     rw_cells psegsS m' (bv_unsigned sp + -96)
       [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -96) ->
     munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2
                (Z_to_bv 64 p) a1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_init) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hsz Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc. rewrite Hsz in Hc.
  zstep. carve_frame 96%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. brc. zstep. zstep.
  apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8. rewrite Hsz. exact Hc.
Qed.

 
Lemma comp_entry_sized : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_size g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 96 \/ bv_unsigned sp <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (j : list byte) (a0' : word),
     rw_cells psegsS m' (bv_unsigned sp + -96)
       [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     stk psegsS m' lo (bv_unsigned sp + -96) ->
     munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 p) a1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hsz Hc L1 L2 L3 L4 ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  zstep. carve_frame 96%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. rewrite (sx32_small (gz_size g)) by (clear - Hsz; lia). zstep. zstep. br_ne_t K.
  apply evt_done. eapply HP; [exact FR | exact ST | exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8. exact Hc.
Qed.

 
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun
  GzWriteRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzWriteS ZliftSeqDP GzZrC3 GzZrC5 GzZrC8m.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Lemma sbind_run : forall {A B} (m : ZIface.SM ZHooksS.zgS A) (f : A -> ZIface.SM ZHooksS.zgS B) gh a gh',
  m gh = Prog.MRet (a, gh') -> ZIface.sbind m f gh = f a gh'.
Proof. intros A B m f gh a gh' H. unfold ZIface.sbind. rewrite H. reflexivity. Qed.

Local Ltac sb H := apply GzZrC3.sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

 
Lemma gz_init_avail : forall {G} (hk : ZHooksS.gzhooks G) gzerr (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk gzerr g gh = Prog.MRet (a, gh') -> fst a = 0 -> gz_avail_in (snd a) = gz_avail_in g.
Proof.
  intros G hk gzerr g gh a gh' H H0. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply GzZrC3.sret_mret in H. destruct H as [-> _]. reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply GzZrC3.sret_mret in H. destruct H as [-> _]. reflexivity.
           ++ sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
        -- sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
      * sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
  - sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
Qed.

 
Definition ck (flush : Z) (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst * list Z) :=
  let '(r0, g1) := rg in
  if r0 =? -1 then ZIface.sret (-1, g1, [])
  else gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush.

Lemma ck_lfr : forall garb flush rg, GzRunFacts.gz_lfr garb (fun hk => ck flush rg hk).
Proof.
  intros garb flush [r g1]. unfold ck. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_comp_x].
Qed.

 
Lemma comp_init_seq : forall g flush d st (Q : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> 0 <= flush <= 5 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (GzWriteS.gz_init_z g d) st Q1 ms ->
  (forall r g1 es d1 st1 ms1,
     GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) -> (r = 0 \/ r = -1) ->
     (r = 0 -> gz_size g1 = gz_want g /\ gz_skip g1 = gz_skip g) ->
     (r = 0 -> gz_avail_in g1 = gz_avail_in g) ->
     GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g1), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ck flush (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_comp_z g [] flush d) st Q ms.
Proof.
  intros g flush d st Q ms Q1 WW Hs0 FL SW Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
    as ([r g1] & gh1 & es & Erun & _ & Esch & Ecfg & Hev & Etk & Ent & _ & _ & SW1 & Hw).
  pose proof (GzZrC3.gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
  pose proof (GzZrC8m.gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
  pose proof (gz_init_avail _ _ g _ _ _ Erun) as RAV. cbn [fst snd] in RAV.
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Hev.
  pose proof (GzZrC8m.wok_want g (proj1 WW)) as HWt.
  unfold GzWriteS.gz_comp_z.
  refine (GzZrC5.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => ck flush rg hk)) d st Q ms _ _).
  { cbv beta. unfold gz_comp_x at 1. rewrite (proj2 (Z.eqb_eq _ _) Hs0). cbv iota.
    rewrite !(sbind_run _ _ _ _ _ Erun). unfold ck. cbv beta iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb]. unfold gz_comp_x.
      rewrite (proj2 (Z.eqb_neq (gz_size g1) 0) ltac:(rewrite (proj1 (R0 eq_refl)); lia)). reflexivity.
    - reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1. unfold ck. cbv iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb].
      destruct (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 FL
                  ltac:(rewrite (proj1 (R0 eq_refl)); lia) (Permutation_refl _)
                  (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1)
        as (a' & gh' & es' & E' & _ & S' & C' & _).
      exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto.
    - eexists; eexists; split; [reflexivity| cbn; auto]. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (ck_lfr ZHooksD.G0 flush (r, g1) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
           (fun rg hk => ck flush rg hk)
           d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Erun E2l Hi).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g1 es d1 st1 ms1 Hw R01 R0 RAV Hev Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzZrC0 GzZrC0b GzZrC1 GzZrC1b GzZrC9a RMallocTree
  Pf.GzCompBody5P GzReadFrameP GzRepsC GzDpostSeqP GzFpResultInstP GzRpresFreshP GzKeepSeqP GzZrC5d RMalloc_iface
  GzZrC9h GzBmapLawsInstP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

#[local] Abbreviation blk := MallocBlocks.block.

Section CompGen.
  Context {rc : runConstT}.

   
  Lemma cg_frame_kept : forall (sp tp : word) (lo : Z) (LBx : list blk) (X : Z -> Prop) (m m' : mem) (j : list byte)
      (s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word),
    ATOP <= lo -> lo + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 -> tp = Z_to_bv 64 GzCallConcP.gzc_RATP ->
    PSpPres.rpres LBx (bv_unsigned sp + -96)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) m m' ->
    (forall a, X a -> a < bv_unsigned sp + -96) ->
    rw_cells PS m (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  Proof.
    intros sp tp lo LBx X m m' j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra HAT Hlo HS Etp RP HX FR.
    pose proof (@ATOP_lo rc) as AL.
    assert (XS : forall a, GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a -> a < ATOP).
    { intros a H. destruct H as [H|[H|H]].
      - apply (GzCallConcP.gzc_tsys_below a). left. exact H.
      - apply (GzCallConcP.gzc_tsys_below a). right. rewrite <- Etp. exact H.
      - exact (proj2 (GzCallConcP.gzc_sched_below a H)). }
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells
              (fun a => a < bv_unsigned sp + -96) m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (XS a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))) with 96 in Ha. lia.
  Qed.

   
  Lemma comp_exit : forall (D T : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list blk) (ra sp gp tp : word)
      (fc0 : bv 32) (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
      (Xk : Z -> Prop) (r : Z) (gF : gzst) (ext' : list Z) (mF : mem) (stF : PState) (dF : DS) (LBLF : list blk)
      (fcF : bv 32) (ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s3' s4' s5' s6' s7' s8' s9' t3 t4 t5 t6 : word)
      (F' : bvmap 5 word),
    GzZrC0.ZCPRE D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 96 <= D ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp + -96)) tp LB LBL0 Xk lo m1 stF dF mF LBLF fcF B ->
    rw_cells PS mF (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    (forall a, Xk a -> gzfp (Lof d0 LBL0) p g0 a \/ bv_unsigned sp + -96 <= a < bv_unsigned sp) ->
    GzCallP.gz_bkeep d0 dF LBL0 (gzfp (Lof d0 LBL0) p g0) -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 dF LBL0 LBLF ->
    GzZrC0.ZWH mF dF LBLF p gF -> GzZrC0b.zbufkeep (Lof d0 LBL0) (Lof dF LBLF) g0 gF ->
    GzZrC0b.in_bytes_kept (Lof d0 LBL0) g0 m0 mF ->
    evt PS (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0
              ((r, gF, ext'), dF) stF)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 r)
               s3' s4' s5' s6' s7' s8' s9' s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrPS.f_gz_comp + 652)) fcF None mF (seg_rom PS)).
  Proof.
    intros D T m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xk r gF ext' mF stF
      dF LBLF fcF ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s3' s4' s5' s6' s7' s8' s9' t3 t4 t5 t6 F'
      PRE HD MU1 WM1 CP FR HX BK LK HW BUF INB.
    destruct (GzZrC1b.zcpre_mem D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
      by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    rewrite Espk in STF.
    eapply (comp_epi ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 r) s3' s4' s5' s6' s7' s8' s9' s10
              s11 t3 t4 t5 t6 F' fcF mF lo sp j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra _ FR STF LO0 ltac:(lia) SPR).
    intros STE.
    unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact (conj HW (conj BUF INB))]]].
    apply (GzZrC9a.zpost_wf D T m0 st0 d0 LB LBL0 ra sp (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc0 fcF lo B m1 mF mF Xk
             (gzfp (Lof d0 LBL0) p g0) stF dF LBLF PRE).
    - rewrite Espk. lia.
    - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
    - exact WM1.
    - exact CP.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
      cbn [cfr cells_size csize] in STK.
      replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
        with (bv_unsigned sp) in STK by lia.
      exact STK.
    - intros a Ha. rewrite Espk. exact (HX a Ha).
  Qed.

   
  Lemma cg_state_listed : forall m d (LBL : list blk) p g, GzZrC0.ZWH m d LBL p g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL p g HW a Ha.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    exists k. split; [exact Ik'| lia].
  Qed.

   
  Lemma cg_fp_listed : forall (d : DS) (LBL : list blk) p g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL p g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

   
  Lemma cg_zwh_agree : forall (m m' : mem) (d : DS) (LBL : list blk) p (g : gzst), GzZrC0.ZWH m d LBL p g ->
    Frame.wmono PS m m' -> (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) -> GzZrC0.ZWH m' d LBL p g.
  Proof.
    intros m m' d LBL p g HW WM HA.
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    refine (conj Hmd (conj _ (conj Hhv (conj _ HIH)))).
    - exact (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) (Lof d LBL) p g
               GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl) HA).
    - destruct Hwh as [W Hs]. split; [exact W|].
      intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (GzStateP.rw_cells_agree PS m m' _ _ RC WM).
      intros a Ha. apply HA. left. change (Z.of_nat (cells_size [GzStateP.c8 (GzStateP.gz_ptr_val (blk_addr k)
                                                                            (gz_next_in g))])) with 8 in Ha. lia.
  Qed.

   
  Lemma zpre_push96 : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list blk)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 96 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 96) ->
    GzZrC0.ZCPRE D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 96)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1b.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  GzRpresLawsP.gz_tls_belowP
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 96) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 96)) with 96 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (GzZrC9a.zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1b.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.

  Lemma cg_in_blks_app_l : forall (L1 L2 : list blk) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
  Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

  Lemma cg_sys_wf : forall D T m st (d : DS) LB LBL ra sp tp fc lo B, GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _]. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre, sys_cells in SY.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assumption.
  Qed.

  Lemma cg_ra72_even : bv_unsigned (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) mod 2 = 0.
  Proof. vm_compute. reflexivity. Qed.

  Lemma cg_ret72 : ret_pc (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) = Z_to_bv 64 (AddrPS.f_gz_comp + 72).
  Proof. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma cg_wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

   
  Lemma cg_bkeep_comp : forall (d d1 d' : DS) (LB LBL LBL1 : list blk) (X Y : Z -> Prop),
    GzCallP.gz_bkeep d d1 LBL X ->
    (forall k, In k LBL -> In k LBL1 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d1 d' LBL1 Y ->
    (forall a, Y a -> X a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    GzCallP.gz_bkeep d d' LBL X.
  Proof.
    intros d d1 d' LB LBL LBL1 X Y BK0 LV BK1 FPY x e L0.
    destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
    destruct (BK1 x e Ld) as [Ld'|HY]; [left; exact Ld'| right].
    intros k Hk Eid a Ha.
    destruct (LV k Hk) as [HkL|HXk].
    - destruct (FPY a (HY k HkL Eid a Ha)) as [He|Hn]; [exact He|].
      exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
    - exact (HXk a Ha).
  Qed.
End CompGen.

Section GzCompGenP.
  Context {rc : runConstT}.
  Variables (D T Di Ti Db Tb : Z).
  Hypothesis HINIT : GzZrC0b.zinit_at5 Di Ti.
  Hypothesis HBODY : GzCompBody5P.zcomp_body_at5 Db Tb.
  Hypothesis HB : 0 <= Di /\ Di + 96 <= D /\ 0 <= Db /\ Db <= D /\ 0 <= Ti /\ Ti <= T /\ 0 <= Tb /\ 7 + Tb <= T.

   
  Theorem zcomp_at5_general : GzZrC0b.zcomp_at5 D T.
  Proof using HB HBODY HINIT.
    destruct HB as (HDi0 & HDi & HDb0 & HDb & HTi0 & HTi & HTb0 & HTb).
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush ext lo B Ha0 Ha1 HFL HW HE1 HE2 PRE.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (GzZrC1b.zcpre_mem D T m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH & LR0 & ND0 & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (Etp & HSP16 & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _ & IDS0).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct HS as (k & Ek & Eka & Hks).
    pose proof HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (_ & _ & Hbel).
    assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
    assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
    assert (HLS : lo + 96 <= bv_unsigned sp) by (clear - Hlo HDi HDi0; lia).
    assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (PSP : p + 248 <= bv_unsigned sp - 96) by (clear - Eka Hks Hbel HAT Hlo HDi HDi0; lia).
    pose proof (proj1 (proj1 Hwh)) as WK.
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0 | Hsn].
    -  
      pose proof WK as WK'. unfold gz_wok in WK'.
      destruct WK' as (_ & HW8 & HWw2 & _ & _ & _ & _ & _ & HSZ0 & _).
      destruct (HSZ0 Hs0) as (Ein & Eout & _ & Eav).
      assert (Eext : ext = []) by (apply HE2; right; exact Eav). subst ext.
      pose proof (proj1 Hwh) as WW.
      pose proof (cg_sys_wf D T m st d LB LBL ra sp tp fc lo B PRE) as SW.
      pose proof (cg_state_listed m d LBL p g HW) as HSL.
      assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a /\ a < ATOP).
      { intros a Ha. destruct (cg_fp_listed d LBL p g a HSL Ha) as (k0 & Hk0 & Hka).
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k0 RH ltac:(apply in_or_app; right; exact Hk0))
          as (H0 & _ & H2).
        clear - Hka H0 H2. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g [] flush d) st
                                         (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p
                                            m g d) ms')); [| intros ms' H; exact H].
      apply (comp_to_init ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hs0 Hc L1 L2 L3 L4 ST HLO
               HLS HSH (or_introl PSP) MI).
      intros m1 j FR1 ST1 MU1 WM1 MI1 _.
      assert (HW1 : GzZrC0.ZWH m1 d LBL p g).
      { apply (cg_zwh_agree m m1 d LBL p g HW WM1). intros a Ha.
        destruct (FPB a Ha) as (H0 & H2).
        apply MU1. rewrite (cg_wa_val a ltac:(clear - H0 H2 AH; lia)). cbn [outside].
        split; [clear - H2 HAT HLS; lia| exact I]. }
      assert (PREI : GzZrC0.ZCPRE Di Ti m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gz_comp + 72))
                       (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc lo B).
      { replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        apply (zpre_push96 D T Di Ti m m1 st d LB LBL ra _ sp tp fc lo B PRE HDi0 HDi ltac:(lia)
                 ltac:(clear - Hbud HTi; lia) cg_ra72_even MU1 WM1 MI1).
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST1. }
      apply (comp_init_seq g flush d st _ _
               (GzZrC0b.ZWPOST5 GzZrC0.ZWH (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp
                  (Z_to_bv 64 p) a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m1 g d) WW Hs0 HFL SW).
      { exact (HINIT (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2
                 (Z_to_bv 64 p) a1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
                 st d LB LBL p g lo B ltac:(apply unsigned_lit; lia) HW1 Hs0 PREI). }
      intros r g1 es d1 st1 ms1 WR R01 R0 RAV EV NT ALN ESC ECF SW1 Q1H.
      unfold GzZrC0b.ZWPOST5 in Q1H. cbv beta iota in Q1H.
      destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m2
                       & LBL2 & Ems & CPI & BKI & LKI & HW2).
      subst ms1. rewrite cg_ret72.
      pose proof WR as (WW1 & PW & ESELF & _). cbn [snd] in WW1, PW, ESELF.
      assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
        by (apply unsigned_lit; lia).
      pose proof CPI as CPI0. destruct CPI0 as [DPI [_ [NDI IDI]]].
      destruct DPI as (MI2 & ST2 & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
      rewrite Espk in ST2, RP2.
      assert (FR2 : rw_cells PS m2 (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { apply (cg_frame_kept sp tp lo (LB ++ LBL) (gzfp (Lof d LBL) p g) m1 m2 j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                 HAT HLS HSH Etp RP2).
        - intros a Ha. destruct (FPB a Ha) as (_ & H2). clear - H2 HAT HLS. lia.
        - exact FR1. }
      assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7).
      { rewrite ALN. unfold GzRunFacts.gz_tick_end.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - Han Hbud NT HTb HTb0; lia).
        clear - NT. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                                        (fun hk => ck flush (r, g1) hk) d1) st1
                                         (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p
                                            m g d) ms')); [| intros ms' H; exact H].
      apply (comp_after_init (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) gp tp t0' t1' t2' (Z_to_bv 64 p) a1 a1' a2' a3' a4'
               a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 r sp _
               ltac:(destruct R01 as [-> | ->]; lia)).
      +  
        intros Er. subst r.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g1, []) d1 st1 _ _)).
        unfold DslMonad.retD. apply implM_ret.
        apply (comp_exit D T m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 (gzfp (Lof d LBL) p g) (-1) g1 [] m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) t0' t1' t2'
                 (Z_to_bv 64 p) a1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s3 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6' F'
                 PRE ltac:(lia) MU1 WM1 CPI FR2 (fun a Ha => or_introl Ha) BKI LKI HW2).
        * split; intros b0 s0' H; [rewrite Ein in H| rewrite Eout in H]; discriminate.
        * intros b0 s0' k0 a0' H. rewrite Ein in H. discriminate.
      +  
        intros Er.
        assert (Er0 : r = 0) by (destruct R01 as [E0|E0]; [exact E0| contradiction]). subst r.
        destruct (R0 eq_refl) as (Esz1 & _).
        assert (Hsn1 : gz_size g1 <> 0) by (rewrite Esz1; clear - HW8; lia).
        pose proof (RAV eq_refl) as Eav1. rewrite Eav in Eav1.
        refine (GzZrC5.zliftS_run_eq _ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                  d1 st1 _ _ _ _); [reflexivity|].
        assert (CPsp : GzZrC1.ZCPOSTC sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m2 LBL2 fc' B).
        { apply (GzZrC9a.zpost_wf D T m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc fc' lo B m1 m2 m2
                   (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g) st1 d1 LBL2 PRE).
          - rewrite Espk. lia.
          - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
          - exact WM1.
          - exact CPI.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI2.
          - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as STK.
            cbn [cfr cells_size csize] in STK.
            replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
              with (bv_unsigned sp) in STK by lia.
            exact STK.
          - intros a Ha. left. exact Ha. }
        assert (PREB : GzZrC0.ZCPRE Db Tb m2 st1 d1 LB LBL2 ra sp tp fc' lo B).
        { apply (GzZrC9a.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (gzfp (Lof d LBL) p g) st1 d1 m2 LBL2 fc'
                   PRE CPsp).
          - intros a Ha. exact (cg_in_blks_app_l LB LBL a (cg_fp_listed d LBL p g a HSL Ha)).
          - exact HDb.
          - exact Hra.
          - exact ESC.
          - exact ECF.
          - exact (proj1 TK).
          - clear - TK Hbud HTb. lia. }
        pose proof (GzZrC9h.zwh_blks m2 d1 LBL2 p g1 HW2) as (NDO & INC).
        assert (HB1 : implM PS (GzWriteS.gz_comp_z g1 [] flush d1) st1
                        (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL2 lo B p m2 g1 d1)
                        (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0' t1' t2'
                                 (Z_to_bv 64 p) a1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
                                 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                            F' (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) fc' None m2 (seg_rom PS))).
        { apply (HBODY ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) t0' t1' t2'
                   a1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6'
                   F' fc' m2 m2 j st1 d1 LB LBL2 p g1 flush [] lo B Ha1 HFL HW2 Hsn1).
          - intros a _ Hav. rewrite Eav1 in Hav. lia.
          - intros _. reflexivity.
          - exact PREB.
          - apply Frame.munch_refl.
          - apply wmono_refl.
          - exact MI2.
          - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST2.
          - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact FR2. }
        replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        unfold GzWriteS.gz_comp_z in HB1.
        pose proof (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free PS _ ZHooksD.G0
                      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                      GzCompRunPf.ntk 1 d1 (gz_blks g1) (GzCompRunPf.rc_rel g1 (gz_blks g1)) 1 st1 _ _
                      (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 HFL Hsn1 (Permutation_refl _))
                      SW1 GzCompRunPf.ntk_le1 NDO INC NDI (proj1 IDI) ltac:(clear - TK Han; lia)
                      ltac:(clear - TK Hbud HTb HTb0; lia) HB1) as HB2.
        apply (implM_mono PS _ _ _ _ _ HB2).
        intros [[[r' g'] ext'] d'] st' ms' [HP OK]. cbn [snd] in OK.
        unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5 in HP |- *. cbv beta iota in HP |- *.
        destruct HP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F'' & fc'' & m' & LBL'
                        & Ems' & CPB & BKB & LKB & HWB & _ & _).
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F'', fc'', m', LBL'.
        split; [exact Ems'|].
        assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
        { intros b Hb. apply (Permutation_in _ PW) in Hb.
          exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b Han ltac:(clear - NT Hbud HTb HTb0; lia) EV Hb). }
        assert (FPY : forall a, gzfp (Lof d1 LBL2) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha.
          destruct (GzFpResultInstP.gz_fp_keepP st1 d d1 LB LBL LBL2 m2 p g g1 (gzfp (Lof d LBL) p g) RH2 LR0 ND0 LR2 NDI
                      LV2 BKI IDS0 ESELF BREL a Ha) as [H1|[H1|H1]];
            [left; exact H1| left; exact H1| right; exact H1]. }
        split; [| split; [| split; [| split; [exact HWB| split]]]].
        * apply (GzZrC1.cpost_shrink sp tp LB LBL LBL' (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) lo B m m' st' d'
                   fc'' (GzZrC1.cpost_trans sp tp LB LBL LBL2 LBL' _ _ lo B m m2 m' st1 st' d1 d' fc' fc'' CPsp CPB)).
          intros a Ha. destruct (FPY a Ha) as [He|Hn]; [left; exact He| right]. split.
          -- apply (GzRpresFreshP.gz_rclient_freshP st1 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a RH2).
             ++ exact (cg_in_blks_app_l LB LBL2 a (cg_fp_listed d1 LBL2 p g1 a (cg_state_listed m2 d1 LBL2 p g1 HW2) Ha)).
             ++ exact Hn.
             ++ destruct (cg_fp_listed d1 LBL2 p g1 a (cg_state_listed m2 d1 LBL2 p g1 HW2) Ha) as (k0 & Hk0 & Hka).
                destruct (GzCallConcP.gzc_rheap_below st1 (LB ++ LBL2) m2 k0 RH2
                            ltac:(apply in_or_app; right; exact Hk0)) as (_ & _ & H2).
                clear - Hka H2 HAT HLS. lia.
          -- intros HL. apply Hn. exact (cg_in_blks_app_l LB LBL a HL).
        * exact (cg_bkeep_comp d d1 d' LB LBL LBL2 (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) BKI LV2 BKB FPY).
        * assert (NDL2 : List.NoDup (map blk_id LBL2)).
          { pose proof (GzBmapLawsInstP.rheap_nodup_P st1 (LB ++ LBL2) m2 RH2) as NDA.
            rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
          exact (GzKeepSeqP.gz_lkeep_trans d d1 d' LBL LBL2 LBL' LKI LKB OK (proj1 IDS0) (proj1 TK) LR0 LR2 NDL2).
        * split; intros b0 s0' H; [rewrite Ein in H| rewrite Eout in H]; discriminate.
        * intros b0 s0' k0 a0' H. rewrite Ein in H. discriminate.
    -  
      assert (Hsz : 0 < gz_size g < 2^31).
      { unfold gz_wok in WK. destruct WK as (_ & HW8 & HW2 & _ & _ & _ & _ & _ & _ & HNZ).
        destruct (HNZ Hsn) as (Eszw & _). clear - Eszw HW8 HW2. lia. }
      assert (PREb : GzZrC0.ZCPRE Db Tb m st d LB LBL ra sp tp fc lo B).
      { exact (GzZrC9a.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m LBL fc PRE
                 (GzZrC1b.cpost_refl D T m st d LB LBL ra sp tp fc lo B (fun _ => False) PRE ltac:(lia))
                 (fun a H => False_ind _ H) HDb Hra eq_refl eq_refl (Z.le_refl _) ltac:(clear - Hbud HTb HTb0; lia)). }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g ext flush d) st
                                         (GzZrC0b.ZCPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p
                                            m g d) ms')); [| intros ms' H; exact H].
      apply (comp_entry_sized ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hsz Hc L1 L2 L3 L4 ST HLO
               HLS HSH (or_introl PSP) MI).
      intros m' j a0' FR ST' MU WM MI' _.
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in FR, ST' |- * by lia.
      exact (HBODY ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a1 a0' a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 F fc m m' j st d LB LBL p g flush ext lo B
               Ha1 HFL HW Hsn HE1 HE2 PREb MU WM MI' ST' FR).
  Qed.
End GzCompGenP.
