(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeRangesAU ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt4SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_open.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition tso_body (s : sysS) (e flags en : Z) : Z * Z * sysS :=
  let err := open_check s flags in
  if negb (err =? 0) then (-1, err, s)
  else
    let cls := entry_class K_OPEN en in
    if cls =? 1 then (-1, ENOMEM, s)
    else if cls =? 2 then (-1, EACCES, s)
    else if cls =? 3 then (-1, EMFILE, s)
    else if cls =? 4 then (-1, ENFILE, s)
    else let (fd, s) := open_commit s flags in (fd, e, s).

Lemma tso_sys_open_body : forall s e flags,
  sys_open s e flags = tso_body (ticked s K_OPEN) e flags (entry_of s K_OPEN).
Proof. intros. unfold sys_open. rewrite tick_split. reflexivity. Qed.

Lemma tso_body_err : forall s e flags en, open_check s flags <> 0 ->
  tso_body s e flags en = (-1, open_check s flags, s).
Proof.
  intros s e flags en H. unfold tso_body. cbv zeta.
  replace (open_check s flags =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). reflexivity.
Qed.

Lemma tso_body_cls : forall s e flags en c, open_check s flags = 0 -> entry_class K_OPEN en = c -> 1 <= c <= 4 ->
  tso_body s e flags en = (-1, nth (Z.to_nat c) [0; ENOMEM; EACCES; EMFILE; ENFILE] 0, s).
Proof.
  intros s e flags en c H C R. unfold tso_body. cbv zeta. rewrite H, C.
  assert (D : c = 1 \/ c = 2 \/ c = 3 \/ c = 4) by lia.
  destruct D as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

Lemma tso_body_ok : forall s e flags en, open_check s flags = 0 -> entry_class K_OPEN en = 0 ->
  tso_body s e flags en = (fst (open_commit s flags), e, snd (open_commit s flags)).
Proof.
  intros s e flags en H C. unfold tso_body. cbv zeta. rewrite H, C.
  destruct (open_commit s flags); reflexivity.
Qed.

 
Lemma tso_class_byte : forall en, 0 <= en < 256 -> entry_class K_OPEN en = en mod 5.
Proof.
  intros en H. unfold entry_class. replace (en <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma tso_class_none : entry_class K_OPEN (-1) = 0.
Proof. reflexivity. Qed.

 
Local Ltac tso_fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

Section TsoIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tso_rest_err : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  open_check st flags <> 0 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (st) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (open_check st flags))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros OCN SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  -  
    lstep. if_cases KC; zify_cond KC.
    + exfalso. apply OCN. rewrite land_ones64_id in KC by (pose proof (oc_range st flags); lia). exact KC.
    + lstep. lstep. lstep. lstep. lstep.
      lstep. lstep. lstep. lstep.
      repeat lstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. unfold sys_postA.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
               lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                 refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                 [ lia | lia | lia
                 | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                   repeat split; try exact I; clear - Hx EAM; lia ]
               end |].
      split; [| exact ERR].
      lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
        apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
      end.
      intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
  -  
    lstep. if_cases KC; zify_cond KC.
    + lstep. lstep. lstep. lstep. lstep.
      lstep. lstep. lstep. lstep.
      repeat lstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. unfold sys_postA.
      do 15 eexists. split; [reflexivity |].
      split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
      split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
               lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                 refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                 [ lia | lia | lia
                 | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                   repeat split; try exact I; clear - Hx EAM; lia ]
               end |].
      split; [| exact ERR].
      lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
        apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
      end.
      intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
    + exfalso. apply OCN. rewrite land_ones64_id in KC by (pose proof (oc_range st flags); lia). exact KC.
Qed.

Lemma tso_rest_ok_past : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  L <= P -> open_check st flags = 0 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (snd (open_commit st flags)) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (bv_unsigned errv))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (fst (open_commit st flags)))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros PAST OC0 SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - lstep. if_cases KC; zify_cond KC.
    + lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
      release_frame FR ST (bv_unsigned sp).
      clear MU2.
      lazymatch type of HML with _ <= _ - (96 + ?KK) =>
        assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m (bv_unsigned sp) (32 + KK))
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (bv_unsigned sp - (96 + KK)) (96 + KK));
              [lia | lia | lia | lia | lia | exact SZK])
      end.
      eapply (open_commit_walk RNG RIMG);
        [ exact SC | exact MI | exact FL | exact ST | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia) | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia)
        | exact IHI | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia | exact S16 | exact SZKA | exact RT | exact RTI | exact SAS
        | exact RSTK |].
      intros t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' m' MUc WMc MIc STc SCc.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUc.
      match type of MU with munch ?W _ _ =>
        assert (MUc' : munch W m m')
          by (refine (munch_weaken _ _ _ _ _ MUc); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
      end.
      apply evtF_done. unfold sys_postA.
      do 15 eexists. split; [reflexivity |].
      split; [exact MUc' |]. split; [exact WMc |]. split; [exact MIc |]. split; [exact STc |].
      split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
               lazymatch type of MUc with munch ?W4 ?m4 ?mf =>
                 refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MUc);
                 [ lia | lia | lia
                 | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                   repeat split; try exact I; clear - Hx HML; lia ]
               end |].
      split; [exact SCc |].
      try rewrite Z_to_bv_unsigned_id.
      refine (rw_cells_magree psegsAUS _ _ m' _ _ (magree_of_munch psegsAUS _ _ m' MUc WMc) ERR _).
      intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. repeat split; try exact I; destruct SEP1, SEP3; lia.
    + exfalso. apply KC. rewrite OC0. reflexivity.
  - exfalso. apply (proj1 (sx32_u32_lt P L RP ltac:(lia))) in KT. lia.
Qed.

Lemma tso_rest_cls0 : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  P < L -> open_check st flags = 0 -> nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 mod 5 = 0 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (snd (open_commit st flags)) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (bv_unsigned errv))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (fst (open_commit st flags)))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros IN OC0 HK SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - exfalso. apply (proj2 (sx32_u32_lt P L RP ltac:(lia))) in IN. lia.
  - lstep. if_cases KC; zify_cond KC.
    + exfalso. apply KC. rewrite OC0. reflexivity.
    +  
      pose proof (sys_cells_wf _ _ _ _ SC) as WF0.
      pose proof WF0 as WF. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & WRL & WRP & WRC & WRF).
      assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
      pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m st 0 WF0 HN0) SC) as SC0.
      destruct SC0 as (_ & _ & _ & _ & _ & _ & _ & _ & CT1 & _ & _ & _).
      pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
      assert (HP2 : (Z.to_nat P < 256)%nat) by lia.
      pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                    [(256 * 3 + Z.to_nat P)%nat; 1%nat; (767 - Z.to_nat P)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
      clear CT1. cbn [app mk_CB_cells] in CT3.
      match type of CT3 with rw_cells _ ?mm ?A [?y1; ?y2; ?y3] =>
        apply (proj1 (rw_cells_app psegsAUS mm A [y1] [y2; y3])) in CT3; destruct CT3 as [_ CT3];
        apply (proj1 (rw_cells_app psegsAUS mm _ [y2] [y3])) in CT3; destruct CT3 as [TB _]
      end.
      rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab st))) (256 * 3 + Z.to_nat P)%nat (Z_to_bv 8 0)
                 ltac:(rewrite CW; lia)) in TB.
      rewrite (map_nth (Z_to_bv 8) (concat (s_tab st)) 0) in TB.
      assert (FTL : Forall (fun t => length t = 256%nat) (s_tab st)).
      { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
      rewrite (nth_concat_rows (s_tab st) 3 (Z.to_nat P) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
      apply rw_cells_CB1_C1 in TB.
      match type of TB with rw_cells _ _ ?A _ =>
        replace A with (addr! (AddrAUS.d_fabsent - 1054208) + P + 768) in TB
          by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
      end.
      assert (XR : 0 <= nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 < 256).
      { assert (R2 : In (nth 3 (s_tab st) []) (s_tab st)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
        destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
        apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
      remember (nth (Z.to_nat P) (nth 3 (s_tab st) []) 0) as en eqn:EEN.
      clear CW FTL LB BB LF LT FT LL LP LC SZ WRL WRP WRC WRF WF0 HN0 EEN.
      lstep. lstep. lstep.
      rewrite (sx32_u32_low P RP).
      lstep. lstep. lstep.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
       
      lazymatch goal with |- ?f (MS (TNode _ _ (TNode _ _ (TNode (TNode _ (Some (Z_to_bv 64 ?E)) _) _ _))) _ _ _ _ _ _) =>
        let fn := eval pattern en in E in
        lazymatch fn with ?Fn en =>
          assert (CL5 : forall x, 0 <= x < 256 -> Fn x = x mod 5)
            by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
                assert (H : forallb (fun x => Z.eqb (Fn (Z.of_nat x)) (Z.of_nat x mod 5)) (seq 0 256) = true)
                  by (vm_compute; reflexivity);
                intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
                rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
          pose proof (CL5 en XR) as CE5; cbv beta in CE5; rewrite CE5; clear CL5 CE5
        end
      end.
      pose proof (Z.mod_pos_bound en 5 ltac:(lia)) as M5.
      clear TB HP2 XR.
      lstep. lstep. if_cases K2; zify_cond K2; rewrite (bv_signed_byte (en mod 5) ltac:(clear - M5; lia)) in K2.
      *  
        exfalso. clear - HK K2. lia.
      *  
        lstep. lstep. if_cases K3; zify_cond K3.
        -- exfalso. clear - HK K3. lia.
        -- lstep. lstep. if_cases K4; zify_cond K4.
           ++ clear M5 HK K2 K3 K4.
              lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
              release_frame FR ST (bv_unsigned sp).
              clear MU2.
              lazymatch type of HML with _ <= _ - (96 + ?KK) =>
                assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m (bv_unsigned sp) (32 + KK))
                  by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (bv_unsigned sp - (96 + KK)) (96 + KK));
                      [lia | lia | lia | lia | lia | exact SZK])
              end.
              eapply (open_commit_walk RNG RIMG);
                [ exact SC | exact MI | exact FL | exact ST | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia) | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia)
                | exact IHI | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia | exact S16 | exact SZKA | exact RT | exact RTI | exact SAS
                | exact RSTK |].
              intros t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' m' MUc WMc MIc STc SCc.
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUc.
              match type of MU with munch ?W _ _ =>
                assert (MUc' : munch W m m')
                  by (refine (munch_weaken _ _ _ _ _ MUc); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
              end.
              apply evtF_done. unfold sys_postA.
              do 15 eexists. split; [reflexivity |].
              split; [exact MUc' |]. split; [exact WMc |]. split; [exact MIc |]. split; [exact STc |].
              split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                       lazymatch type of MUc with munch ?W4 ?m4 ?mf =>
                         refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MUc);
                         [ lia | lia | lia
                         | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                           repeat split; try exact I; clear - Hx HML; lia ]
                       end |].
              split; [exact SCc |].
              try rewrite Z_to_bv_unsigned_id.
              refine (rw_cells_magree psegsAUS _ _ m' _ _ (magree_of_munch psegsAUS _ _ m' MUc WMc) ERR _).
              intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. repeat split; try exact I; destruct SEP1, SEP3; lia.
           ++ exfalso. clear - HK K4. lia.
Qed.

Lemma tso_rest_cls1 : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  P < L -> open_check st flags = 0 -> nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 mod 5 = 1 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (st) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (nth (Z.to_nat 1) [0; ENOMEM; EACCES; EMFILE; ENFILE] 0))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros IN OC0 HK SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - exfalso. apply (proj2 (sx32_u32_lt P L RP ltac:(lia))) in IN. lia.
  - lstep. if_cases KC; zify_cond KC.
    + exfalso. apply KC. rewrite OC0. reflexivity.
    +  
      pose proof (sys_cells_wf _ _ _ _ SC) as WF0.
      pose proof WF0 as WF. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & WRL & WRP & WRC & WRF).
      assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
      pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m st 0 WF0 HN0) SC) as SC0.
      destruct SC0 as (_ & _ & _ & _ & _ & _ & _ & _ & CT1 & _ & _ & _).
      pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
      assert (HP2 : (Z.to_nat P < 256)%nat) by lia.
      pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                    [(256 * 3 + Z.to_nat P)%nat; 1%nat; (767 - Z.to_nat P)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
      clear CT1. cbn [app mk_CB_cells] in CT3.
      match type of CT3 with rw_cells _ ?mm ?A [?y1; ?y2; ?y3] =>
        apply (proj1 (rw_cells_app psegsAUS mm A [y1] [y2; y3])) in CT3; destruct CT3 as [_ CT3];
        apply (proj1 (rw_cells_app psegsAUS mm _ [y2] [y3])) in CT3; destruct CT3 as [TB _]
      end.
      rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab st))) (256 * 3 + Z.to_nat P)%nat (Z_to_bv 8 0)
                 ltac:(rewrite CW; lia)) in TB.
      rewrite (map_nth (Z_to_bv 8) (concat (s_tab st)) 0) in TB.
      assert (FTL : Forall (fun t => length t = 256%nat) (s_tab st)).
      { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
      rewrite (nth_concat_rows (s_tab st) 3 (Z.to_nat P) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
      apply rw_cells_CB1_C1 in TB.
      match type of TB with rw_cells _ _ ?A _ =>
        replace A with (addr! (AddrAUS.d_fabsent - 1054208) + P + 768) in TB
          by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
      end.
      assert (XR : 0 <= nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 < 256).
      { assert (R2 : In (nth 3 (s_tab st) []) (s_tab st)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
        destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
        apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
      remember (nth (Z.to_nat P) (nth 3 (s_tab st) []) 0) as en eqn:EEN.
      clear CW FTL LB BB LF LT FT LL LP LC SZ WRL WRP WRC WRF WF0 HN0 EEN.
      lstep. lstep. lstep.
      rewrite (sx32_u32_low P RP).
      lstep. lstep. lstep.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
       
      lazymatch goal with |- ?f (MS (TNode _ _ (TNode _ _ (TNode (TNode _ (Some (Z_to_bv 64 ?E)) _) _ _))) _ _ _ _ _ _) =>
        let fn := eval pattern en in E in
        lazymatch fn with ?Fn en =>
          assert (CL5 : forall x, 0 <= x < 256 -> Fn x = x mod 5)
            by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
                assert (H : forallb (fun x => Z.eqb (Fn (Z.of_nat x)) (Z.of_nat x mod 5)) (seq 0 256) = true)
                  by (vm_compute; reflexivity);
                intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
                rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
          pose proof (CL5 en XR) as CE5; cbv beta in CE5; rewrite CE5; clear CL5 CE5
        end
      end.
      pose proof (Z.mod_pos_bound en 5 ltac:(lia)) as M5.
      clear TB HP2 XR.
      lstep. lstep. if_cases K2; zify_cond K2; rewrite (bv_signed_byte (en mod 5) ltac:(clear - M5; lia)) in K2.
      *  
        exfalso. clear - HK K2. lia.
      *  
        lstep. lstep. if_cases K3; zify_cond K3.
        -- clear M5 HK K2 K3.
           lstep. lstep. lstep. lstep. lstep. lstep.
           lstep. lstep. lstep. lstep. lstep. lstep.
           repeat lstep.
           release_frame FR ST (bv_unsigned sp).
           apply evtF_done. unfold sys_postA.
           do 15 eexists. split; [reflexivity |].
           split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
           split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                    lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                      [ lia | lia | lia
                      | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                        repeat split; try exact I; clear - Hx EAM; lia ]
                    end |].
           split; [| exact ERR].
           lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
             apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
           end.
           intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
        -- exfalso. clear - HK K3. lia.
Qed.

Lemma tso_rest_cls2 : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  P < L -> open_check st flags = 0 -> nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 mod 5 = 2 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (st) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (nth (Z.to_nat 2) [0; ENOMEM; EACCES; EMFILE; ENFILE] 0))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros IN OC0 HK SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - exfalso. apply (proj2 (sx32_u32_lt P L RP ltac:(lia))) in IN. lia.
  - lstep. if_cases KC; zify_cond KC.
    + exfalso. apply KC. rewrite OC0. reflexivity.
    +  
      pose proof (sys_cells_wf _ _ _ _ SC) as WF0.
      pose proof WF0 as WF. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & WRL & WRP & WRC & WRF).
      assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
      pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m st 0 WF0 HN0) SC) as SC0.
      destruct SC0 as (_ & _ & _ & _ & _ & _ & _ & _ & CT1 & _ & _ & _).
      pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
      assert (HP2 : (Z.to_nat P < 256)%nat) by lia.
      pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                    [(256 * 3 + Z.to_nat P)%nat; 1%nat; (767 - Z.to_nat P)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
      clear CT1. cbn [app mk_CB_cells] in CT3.
      match type of CT3 with rw_cells _ ?mm ?A [?y1; ?y2; ?y3] =>
        apply (proj1 (rw_cells_app psegsAUS mm A [y1] [y2; y3])) in CT3; destruct CT3 as [_ CT3];
        apply (proj1 (rw_cells_app psegsAUS mm _ [y2] [y3])) in CT3; destruct CT3 as [TB _]
      end.
      rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab st))) (256 * 3 + Z.to_nat P)%nat (Z_to_bv 8 0)
                 ltac:(rewrite CW; lia)) in TB.
      rewrite (map_nth (Z_to_bv 8) (concat (s_tab st)) 0) in TB.
      assert (FTL : Forall (fun t => length t = 256%nat) (s_tab st)).
      { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
      rewrite (nth_concat_rows (s_tab st) 3 (Z.to_nat P) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
      apply rw_cells_CB1_C1 in TB.
      match type of TB with rw_cells _ _ ?A _ =>
        replace A with (addr! (AddrAUS.d_fabsent - 1054208) + P + 768) in TB
          by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
      end.
      assert (XR : 0 <= nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 < 256).
      { assert (R2 : In (nth 3 (s_tab st) []) (s_tab st)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
        destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
        apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
      remember (nth (Z.to_nat P) (nth 3 (s_tab st) []) 0) as en eqn:EEN.
      clear CW FTL LB BB LF LT FT LL LP LC SZ WRL WRP WRC WRF WF0 HN0 EEN.
      lstep. lstep. lstep.
      rewrite (sx32_u32_low P RP).
      lstep. lstep. lstep.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
       
      lazymatch goal with |- ?f (MS (TNode _ _ (TNode _ _ (TNode (TNode _ (Some (Z_to_bv 64 ?E)) _) _ _))) _ _ _ _ _ _) =>
        let fn := eval pattern en in E in
        lazymatch fn with ?Fn en =>
          assert (CL5 : forall x, 0 <= x < 256 -> Fn x = x mod 5)
            by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
                assert (H : forallb (fun x => Z.eqb (Fn (Z.of_nat x)) (Z.of_nat x mod 5)) (seq 0 256) = true)
                  by (vm_compute; reflexivity);
                intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
                rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
          pose proof (CL5 en XR) as CE5; cbv beta in CE5; rewrite CE5; clear CL5 CE5
        end
      end.
      pose proof (Z.mod_pos_bound en 5 ltac:(lia)) as M5.
      clear TB HP2 XR.
      lstep. lstep. if_cases K2; zify_cond K2; rewrite (bv_signed_byte (en mod 5) ltac:(clear - M5; lia)) in K2.
      *  
        exfalso. clear - HK K2. lia.
      *  
        lstep. lstep. if_cases K3; zify_cond K3.
        -- exfalso. clear - HK K3. lia.
        -- lstep. lstep. if_cases K4; zify_cond K4.
           ++ exfalso. clear - HK K4. lia.
           ++ clear M5 HK K2 K3 K4.
              lstep. lstep. lstep. lstep. lstep. lstep.
              lstep. lstep. lstep. lstep. lstep. lstep.
              repeat lstep.
              release_frame FR ST (bv_unsigned sp).
              apply evtF_done. unfold sys_postA.
              do 15 eexists. split; [reflexivity |].
              split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
              split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                       lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                         refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                         [ lia | lia | lia
                         | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                           repeat split; try exact I; clear - Hx EAM; lia ]
                       end |].
              split; [| exact ERR].
              lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
              end.
              intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
Qed.

Lemma tso_rest_cls3 : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  P < L -> open_check st flags = 0 -> nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 mod 5 = 3 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (st) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (nth (Z.to_nat 3) [0; ENOMEM; EACCES; EMFILE; ENFILE] 0))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros IN OC0 HK SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - exfalso. apply (proj2 (sx32_u32_lt P L RP ltac:(lia))) in IN. lia.
  - lstep. if_cases KC; zify_cond KC.
    + exfalso. apply KC. rewrite OC0. reflexivity.
    +  
      pose proof (sys_cells_wf _ _ _ _ SC) as WF0.
      pose proof WF0 as WF. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & WRL & WRP & WRC & WRF).
      assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
      pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m st 0 WF0 HN0) SC) as SC0.
      destruct SC0 as (_ & _ & _ & _ & _ & _ & _ & _ & CT1 & _ & _ & _).
      pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
      assert (HP2 : (Z.to_nat P < 256)%nat) by lia.
      pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                    [(256 * 3 + Z.to_nat P)%nat; 1%nat; (767 - Z.to_nat P)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
      clear CT1. cbn [app mk_CB_cells] in CT3.
      match type of CT3 with rw_cells _ ?mm ?A [?y1; ?y2; ?y3] =>
        apply (proj1 (rw_cells_app psegsAUS mm A [y1] [y2; y3])) in CT3; destruct CT3 as [_ CT3];
        apply (proj1 (rw_cells_app psegsAUS mm _ [y2] [y3])) in CT3; destruct CT3 as [TB _]
      end.
      rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab st))) (256 * 3 + Z.to_nat P)%nat (Z_to_bv 8 0)
                 ltac:(rewrite CW; lia)) in TB.
      rewrite (map_nth (Z_to_bv 8) (concat (s_tab st)) 0) in TB.
      assert (FTL : Forall (fun t => length t = 256%nat) (s_tab st)).
      { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
      rewrite (nth_concat_rows (s_tab st) 3 (Z.to_nat P) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
      apply rw_cells_CB1_C1 in TB.
      match type of TB with rw_cells _ _ ?A _ =>
        replace A with (addr! (AddrAUS.d_fabsent - 1054208) + P + 768) in TB
          by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
      end.
      assert (XR : 0 <= nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 < 256).
      { assert (R2 : In (nth 3 (s_tab st) []) (s_tab st)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
        destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
        apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
      remember (nth (Z.to_nat P) (nth 3 (s_tab st) []) 0) as en eqn:EEN.
      clear CW FTL LB BB LF LT FT LL LP LC SZ WRL WRP WRC WRF WF0 HN0 EEN.
      lstep. lstep. lstep.
      rewrite (sx32_u32_low P RP).
      lstep. lstep. lstep.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
       
      lazymatch goal with |- ?f (MS (TNode _ _ (TNode _ _ (TNode (TNode _ (Some (Z_to_bv 64 ?E)) _) _ _))) _ _ _ _ _ _) =>
        let fn := eval pattern en in E in
        lazymatch fn with ?Fn en =>
          assert (CL5 : forall x, 0 <= x < 256 -> Fn x = x mod 5)
            by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
                assert (H : forallb (fun x => Z.eqb (Fn (Z.of_nat x)) (Z.of_nat x mod 5)) (seq 0 256) = true)
                  by (vm_compute; reflexivity);
                intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
                rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
          pose proof (CL5 en XR) as CE5; cbv beta in CE5; rewrite CE5; clear CL5 CE5
        end
      end.
      pose proof (Z.mod_pos_bound en 5 ltac:(lia)) as M5.
      clear TB HP2 XR.
      lstep. lstep. if_cases K2; zify_cond K2; rewrite (bv_signed_byte (en mod 5) ltac:(clear - M5; lia)) in K2.
      *  
        lstep. lstep. if_cases K3; zify_cond K3.
        -- clear M5 HK K2 K3.
           lstep. lstep. lstep. lstep. lstep. lstep.
           lstep. lstep. lstep. lstep. lstep. lstep.
           repeat lstep.
           release_frame FR ST (bv_unsigned sp).
           apply evtF_done. unfold sys_postA.
           do 15 eexists. split; [reflexivity |].
           split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
           split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                    lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                      [ lia | lia | lia
                      | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                        repeat split; try exact I; clear - Hx EAM; lia ]
                    end |].
           split; [| exact ERR].
           lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
             apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
           end.
           intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
        -- exfalso. clear - HK K3. lia.
      *  
        exfalso. clear - HK K2. lia.
Qed.

Lemma tso_rest_cls4 : forall (RNG : footprint)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (raC x2 x3 x4 x5 x6 x7 : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (st : sysS) (errv : word) (flags lo P L : Z),
  P < L -> open_check st flags = 0 -> nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 mod 5 = 4 ->
  (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m st ->
  rw_cells psegsAUS m (bv_unsigned sp + -96)
    [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsAUS m lo (bv_unsigned sp + -96) ->
  lo <= bv_unsigned sp - OPEN_DEPTH_A ->
  mem_inv psegsAUS m ->
  ((TrampSysStmt.SYS_END AddrAUS.d_fabsent) <= bv_unsigned sp - OPEN_DEPTH_A \/ bv_unsigned sp <= (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)) ->
  164 <= bv_unsigned tp ->
  (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A m sp tp errv ->
  - 2 ^ 31 <= flags < 2 ^ 31 ->
  0 <= P < 2 ^ 32 -> 0 <= L <= 256 ->
  sys_icpt_preA OPEN_DEPTH_A m RNG sp lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addr tp) 4 ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (sys_postA OPEN_DEPTH_A [(TrampSysStmt.errno_ivl) tp]
              (fun m' => (TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent) m' (st) /\ rw_cells psegsAUS m' (errno_addr tp) [C4 (Z_to_bv 64 (nth (Z.to_nat 4) [0; ENOMEM; EACCES; EMFILE; ENFILE] 0))])
              ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1))
      (MS (mkR raC (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 (Z_to_bv 64 flags) s1
               (Z_to_bv 64 (open_check st flags)) a1 a2 a3 a4 a5 a6 a7 (sx32 (Z_to_bv 64 P)) (sx32 (Z_to_bv 64 L))
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_open + 96))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until L. intros IN OC0 HK SC FR ST LO MI SEP TP EPRE FL RP RLN ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & SAS).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  lstep. if_cases KT; zify_cond KT.
  - exfalso. apply (proj2 (sx32_u32_lt P L RP ltac:(lia))) in IN. lia.
  - lstep. if_cases KC; zify_cond KC.
    + exfalso. apply KC. rewrite OC0. reflexivity.
    +  
      pose proof (sys_cells_wf _ _ _ _ SC) as WF0.
      pose proof WF0 as WF. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & WRL & WRP & WRC & WRF).
      assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
      pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m st 0 WF0 HN0) SC) as SC0.
      destruct SC0 as (_ & _ & _ & _ & _ & _ & _ & _ & CT1 & _ & _ & _).
      pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
      assert (HP2 : (Z.to_nat P < 256)%nat) by lia.
      pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                    [(256 * 3 + Z.to_nat P)%nat; 1%nat; (767 - Z.to_nat P)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
      clear CT1. cbn [app mk_CB_cells] in CT3.
      match type of CT3 with rw_cells _ ?mm ?A [?y1; ?y2; ?y3] =>
        apply (proj1 (rw_cells_app psegsAUS mm A [y1] [y2; y3])) in CT3; destruct CT3 as [_ CT3];
        apply (proj1 (rw_cells_app psegsAUS mm _ [y2] [y3])) in CT3; destruct CT3 as [TB _]
      end.
      rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab st))) (256 * 3 + Z.to_nat P)%nat (Z_to_bv 8 0)
                 ltac:(rewrite CW; lia)) in TB.
      rewrite (map_nth (Z_to_bv 8) (concat (s_tab st)) 0) in TB.
      assert (FTL : Forall (fun t => length t = 256%nat) (s_tab st)).
      { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
      rewrite (nth_concat_rows (s_tab st) 3 (Z.to_nat P) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP2) in TB.
      apply rw_cells_CB1_C1 in TB.
      match type of TB with rw_cells _ _ ?A _ =>
        replace A with (addr! (AddrAUS.d_fabsent - 1054208) + P + 768) in TB
          by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
      end.
      assert (XR : 0 <= nth (Z.to_nat P) (nth 3 (s_tab st) []) 0 < 256).
      { assert (R2 : In (nth 3 (s_tab st) []) (s_tab st)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
        destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
        apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
      remember (nth (Z.to_nat P) (nth 3 (s_tab st) []) 0) as en eqn:EEN.
      clear CW FTL LB BB LF LT FT LL LP LC SZ WRL WRP WRC WRF WF0 HN0 EEN.
      lstep. lstep. lstep.
      rewrite (sx32_u32_low P RP).
      lstep. lstep. lstep.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep.
       
      lazymatch goal with |- ?f (MS (TNode _ _ (TNode _ _ (TNode (TNode _ (Some (Z_to_bv 64 ?E)) _) _ _))) _ _ _ _ _ _) =>
        let fn := eval pattern en in E in
        lazymatch fn with ?Fn en =>
          assert (CL5 : forall x, 0 <= x < 256 -> Fn x = x mod 5)
            by (let H := fresh "H" in let x := fresh "x" in let Hx := fresh "Hx" in
                assert (H : forallb (fun x => Z.eqb (Fn (Z.of_nat x)) (Z.of_nat x mod 5)) (seq 0 256) = true)
                  by (vm_compute; reflexivity);
                intros x Hx; rewrite forallb_forall in H; specialize (H (Z.to_nat x) ltac:(apply in_seq; lia));
                rewrite Z2Nat.id in H by lia; apply Z.eqb_eq; exact H);
          pose proof (CL5 en XR) as CE5; cbv beta in CE5; rewrite CE5; clear CL5 CE5
        end
      end.
      pose proof (Z.mod_pos_bound en 5 ltac:(lia)) as M5.
      clear TB HP2 XR.
      lstep. lstep. if_cases K2; zify_cond K2; rewrite (bv_signed_byte (en mod 5) ltac:(clear - M5; lia)) in K2.
      *  
        lstep. lstep. if_cases K3; zify_cond K3.
        -- exfalso. clear - HK K3. lia.
        -- lstep. lstep. if_cases K4; zify_cond K4.
           ++ exfalso. clear - HK K4. lia.
           ++ clear M5 HK K2 K3 K4.
              lstep. lstep. lstep. lstep. lstep. lstep.
              lstep. lstep. lstep. lstep. lstep. lstep.
              repeat lstep.
              release_frame FR ST (bv_unsigned sp).
              apply evtF_done. unfold sys_postA.
              do 15 eexists. split; [reflexivity |].
              split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
              split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                       lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                         refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
                         [ lia | lia | lia
                         | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                           repeat split; try exact I; clear - Hx EAM; lia ]
                       end |].
              split; [| exact ERR].
              lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
                apply (sys_cells_magree psegsAUS _ _ m4 mf _ (magree_of_munch psegsAUS W4 m4 mf MU2 WM)); [| exact SC]
              end.
              intros a Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP3; lia.
      *  
        exfalso. clear - HK K2. lia.
Qed.

Lemma tramp_sys_openSAU_walk : TrampSysStmt4SAU.tramp_sys_openSAU_stmt4.
Proof.
  unfold TrampSysStmt4SAU.tramp_sys_openSAU_stmt4. intros until lo. intros PRE EPRE -> FL ICP EAM RIMG RSTK RERR.
  unfold OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  rewrite tso_sys_open_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (SCa & SCb & SCc & SCd & SCe & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl3 : 0 <= l3 <= PLAN_MAX)
    by (apply (proj1 (Forall_forall _ _) RL); rewrite EL; right; right; right; left; reflexivity).
  assert (Rp3 : 0 <= p3 < 2 ^ 32)
    by (apply (proj1 (Forall_forall _ _) RP); rewrite EP; right; right; right; left; reflexivity).
  assert (Rc3 : 0 <= c3 < 2 ^ 32)
    by (apply (proj1 (Forall_forall _ _) RC); rewrite EC; right; right; right; left; reflexivity).
  unfold PLAN_MAX in Rl3.
  pose proof (munch_refl [(bv_unsigned sp - OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
   
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent + 40), addr! (AddrAUS.d_fabsent + 88))]%Z m) as MUF.
  pose proof (wmono_refl psegsAUS m) as WM.
  assert (HN0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF0 HN0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & _ & _ & _ & _).
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 64)) in CC by reflexivity end.
  clear SCa SCb SCc SCd SCe.
  destruct (tso_body (ticked s K_OPEN) (bv_unsigned errv) flags (entry_of s K_OPEN)) as [[r e'] s'] eqn:MODEL.
  pose proof (sys_wf_ticked s K_OPEN ltac:(unfold K_OPEN; lia) WF0) as WFt.
  rewrite ticked_eq, EP, EC in WFt, MODEL.
  change (nthz [p0; p1; p2; p3; p4; p5] K_OPEN) with p3 in WFt, MODEL.
  change (nthz [c0; c1; c2; c3; c4; c5] K_OPEN) with c3 in WFt, MODEL.
  change (setz [p0; p1; p2; p3; p4; p5] K_OPEN (m32 (p3 + 1))) with [p0; p1; p2; m32 (p3 + 1); p4; p5] in WFt, MODEL.
  change (setz [c0; c1; c2; c3; c4; c5] K_OPEN (m32 (c3 + 1))) with [c0; c1; c2; m32 (c3 + 1); c4; c5] in WFt, MODEL.
  unfold entry_ms.
  carve_frame 96%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
   
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep.
  apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 p0); C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2)]
           [C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _ (m32 (p3 + 1)) (tick_low p3 Rp3)) in CP.
  apply (rw_cells_C4_low psegsAUS _ _ [C4 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2)]
           [C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _ (m32 (c3 + 1)) (tick_low c3 Rc3)) in CC.
  match type of MUF with munch ?Wt m ?m1 =>
    pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUF WM)
                  ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I;
                        destruct SEP; lia)
                  (proj1 SCK) CP CC) as SC2
  end.
   
  lazymatch type of MUF with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (96 + ?KK) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (96 + KK))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MUF]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MUF | exact WM |];
          intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI3) as RJ3;
    specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3)));
    assert (SAS1 : sys_asanA mc RNG)
      by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MUF]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ]);
    assert (ICP2 : sys_icpt_preA OPEN_DEPTH_A mc RNG sp lo)
      by (exact (conj IHI (conj HML (conj S47 (conj S16 (conj SZKD (conj RT1 (conj RTI2 SAS1))))))));
    assert (EPRE2 : (TrampSysStmt.errno_pre psegsAUS AddrAUS.d_fabsent) OPEN_DEPTH_A mc sp tp errv) by (exact (conj ERR (conj SEP1 SEP3)))
  end end.
  clear MUF RJ1 RJ2 RJ3 CL CP CC.
  lstep. lstep.
  eapply (open_check_walk RNG RIMG); [exact SC2 | exact MI | exact FL |].
  intros a1' a2' a3' a4' a5'.
  tso_fix_ret.
   
  destruct (Z_lt_le_dec p3 l3) as [IN | PAST];
    destruct (Z.eq_dec (open_check (with_counts s [p0; p1; p2; m32 (p3 + 1); p4; p5] [c0; c1; c2; m32 (c3 + 1); c4; c5]) flags) 0) as [OC0 | OCN].
  -  
    assert (ENB : entry_of s K_OPEN = nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_OPEN) with p3.
      change (nthz [l0; l1; l2; l3; l4; l5] K_OPEN) with l3.
      replace (p3 <? l3) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (XR : 0 <= nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0 < 256).
    { assert (R2 : In (nth 3 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R2) as [RL2 RB2].
      apply (proj1 (Forall_forall _ _) RB2). apply nth_In. rewrite RL2. unfold PLAN_MAX. lia. }
    rewrite ENB in MODEL.
    pose proof (Z.mod_pos_bound (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) 5 ltac:(lia)) as M5.
    assert (D : (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) mod 5 = 0 \/ (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) mod 5 = 1 \/ (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) mod 5 = 2 \/ (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) mod 5 = 3 \/ (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) mod 5 = 4)
      by (clear - M5; lia).
    destruct D as [HK | [HK | [HK | [HK | HK]]]].
    + assert (CLS0 : entry_class K_OPEN (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) = 0) by (rewrite (tso_class_byte _ XR); exact HK).
      rewrite (tso_body_ok _ (bv_unsigned errv) _ _ OC0 CLS0) in MODEL. injection MODEL as <- <- <-.
      eapply evtF_mono.
      { eapply tso_rest_cls0;
        [ exact IN | exact OC0 | exact HK | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
        | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
      intros ms' HP. unfold sys_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SZ' QQ))).
    + assert (CLS : entry_class K_OPEN (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) = 1) by (rewrite (tso_class_byte _ XR); exact HK).
      rewrite (tso_body_cls _ (bv_unsigned errv) _ _ 1 OC0 CLS ltac:(lia)) in MODEL. injection MODEL as <- <- <-.
      eapply evtF_mono.
      { eapply tso_rest_cls1;
        [ exact IN | exact OC0 | exact HK | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
        | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
      intros ms' HP. unfold sys_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SZ' QQ))).
    + assert (CLS : entry_class K_OPEN (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) = 2) by (rewrite (tso_class_byte _ XR); exact HK).
      rewrite (tso_body_cls _ (bv_unsigned errv) _ _ 2 OC0 CLS ltac:(lia)) in MODEL. injection MODEL as <- <- <-.
      eapply evtF_mono.
      { eapply tso_rest_cls2;
        [ exact IN | exact OC0 | exact HK | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
        | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
      intros ms' HP. unfold sys_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SZ' QQ))).
    + assert (CLS : entry_class K_OPEN (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) = 3) by (rewrite (tso_class_byte _ XR); exact HK).
      rewrite (tso_body_cls _ (bv_unsigned errv) _ _ 3 OC0 CLS ltac:(lia)) in MODEL. injection MODEL as <- <- <-.
      eapply evtF_mono.
      { eapply tso_rest_cls3;
        [ exact IN | exact OC0 | exact HK | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
        | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
      intros ms' HP. unfold sys_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SZ' QQ))).
    + assert (CLS : entry_class K_OPEN (nth (Z.to_nat p3) (nth 3 (s_tab s) []) 0) = 4) by (rewrite (tso_class_byte _ XR); exact HK).
      rewrite (tso_body_cls _ (bv_unsigned errv) _ _ 4 OC0 CLS ltac:(lia)) in MODEL. injection MODEL as <- <- <-.
      eapply evtF_mono.
      { eapply tso_rest_cls4;
        [ exact IN | exact OC0 | exact HK | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
        | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
      intros ms' HP. unfold sys_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
      exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SZ' QQ))).
  -  
    rewrite (tso_body_err _ (bv_unsigned errv) _ _ OCN) in MODEL. injection MODEL as <- <- <-.
    eapply evtF_mono.
    { eapply tso_rest_err;
      [ exact OCN | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
      | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
    intros ms' HP. unfold sys_postA in HP |- *.
    destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                    EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
    exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
    split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
    exact (conj MI' (conj ST' (conj SZ' QQ))).
  -  
    assert (EN1 : entry_of s K_OPEN = -1).
    { rewrite entry_of_eq, EP, EL. change (nthz [p0; p1; p2; p3; p4; p5] K_OPEN) with p3.
      change (nthz [l0; l1; l2; l3; l4; l5] K_OPEN) with l3.
      replace (p3 <? l3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    rewrite EN1 in MODEL.
    rewrite (tso_body_ok _ (bv_unsigned errv) _ _ OC0 tso_class_none) in MODEL. injection MODEL as <- <- <-.
    eapply evtF_mono.
    { eapply tso_rest_ok_past;
      [ exact PAST | exact OC0 | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
      | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
    intros ms' HP. unfold sys_postA in HP |- *.
    destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                    EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
    exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
    split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
    exact (conj MI' (conj ST' (conj SZ' QQ))).
  -  
    rewrite (tso_body_err _ (bv_unsigned errv) _ _ OCN) in MODEL. injection MODEL as <- <- <-.
    eapply evtF_mono.
    { eapply tso_rest_err;
      [ exact OCN | exact SC2 | exact FR | exact ST | exact LO | exact MI | exact SEP | exact TP | exact EPRE2 | exact FL
      | exact Rp3 | exact Rl3 | exact ICP2 | exact EAM | exact RIMG | exact RSTK | exact RERR ]. }
    intros ms' HP. unfold sys_postA in HP |- *.
    destruct HP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' &
                    EQ & MU' & WM' & MI' & ST' & SZ' & QQ).
    exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', m'.
    split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
    exact (conj MI' (conj ST' (conj SZ' QQ))).
Qed.

End TsoIcpt.

Theorem tramp_sys_openSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt4SAU.tramp_sys_openSAU_stmt4.
Proof. intros rc. exact (@tramp_sys_openSAU_walk rc). Qed.
