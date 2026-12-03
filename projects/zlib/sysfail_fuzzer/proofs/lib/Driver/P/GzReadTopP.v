(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzRunFacts GzReadLfrS GzReadRunPf GzErrorRun GzPathS GzBoundS GzRunS GzRdSFuel GzReadFuelSC
  GzStrErrCalleeS GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFlC8 GzFlC10 GzKeepSeqP GzZrC9h GzBmapLawsInstP GzOpenS GzFlA
  GzFlB GzFpKeepP GzFpResultInstP GzZrC9c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS GzZrW2 GzZrC0 GzZrC1 GzZrC1b
  GzZrC9a GzReadFrameP GzReadP GzReadPW2 GzErrNullP GzReadTopW1 GzReadTopC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzCalleeSeqE GzReadTopN ArmStmtS RMallocRep GzReadTopK
  GzReadTopE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation RFREE_STACKP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK.

 
Lemma rd_ranges : forall g, gz_ranges g ->
  -2^31 <= gz_mode g < 2^31 /\ -2^31 <= gz_err g < 2^31 /\ -2^31 <= gz_again g < 2^31.
Proof. intros g H. unfold gz_ranges, gz_s32 in H. tauto. Qed.

 
Lemma rd_rhinv_facts : forall g, GzReadM.gz_rhinv g ->
  (gz_again g = 0 \/ gz_again g = 1) /\ 0 <= gz_have g < 2^31.
Proof.
  intros g H.
  destruct H as (_ & _ & _ & Hh0 & Hhn & _ & _ & _ & Hag & _ & _ & _ & _ & _ & Hsz & _).
  split; [exact Hag|].
  destruct (Z.eq_dec (gz_have g) 0) as [E|N]; [lia|].
  destruct (Hhn ltac:(lia)) as (Hn0 & Hn1). lia.
Qed.

 
Lemma rd_len_word : forall (w : word) len, w = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 w ->
  bv_unsigned w mod 4294967296 = len -> 0 <= len < 2^31 -> w = Z_to_bv 64 len.
Proof.
  intros w len E Hm Hl. rewrite E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32. f_equal.
  unfold bv_swrap, bv_wrap.
  replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  subst len. change (2 ^ 31) with 2147483648 in Hl.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma rd_sx32_s32 : forall e, -2^31 <= e < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32. f_equal.
  rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap.
  replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  replace (bv_modulus 64) with 18446744073709551616 by reflexivity.
  change (2 ^ 31) with 2147483648 in He.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma rd_serious_ne : forall g, GzReadM.gz_serious g = true -> gz_err g <> 0 /\ gz_err g <> -5.
Proof.
  intros g H. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in H.
  destruct (Z.eqb_spec (gz_err g) 0); destruct (Z.eqb_spec (gz_err g) (-5)); cbn in H; try discriminate. lia.
Qed.

 
Lemma rd_CB0 : forall (m : mem) a, 0 <= a <= 2^64 -> rw_cells PS m a [CB 0 []].
Proof.
  intros m a H. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

 
Definition RM (f sf : nat) (len : Z) {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G (list Z * gzst) :=
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f len g.

Definition KR {G} (hk : ZHooksS.gzhooks G) (r : list Z * gzst) : ZIface.SM G (Z * list Z * gzst) :=
  let '(bytes, g1) := r in
  if (length bytes =? 0)%nat then
    if GzReadM.gz_serious g1 then ZIface.sret (-1, bytes, g1)
    else if negb (gz_again g1 =? 0) then
      ZIface.sbind (ZHooksS.gh_errno hk) (fun e =>
        ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e))) (fun g2 =>
          ZIface.sret (-1, bytes, g2)))
    else ZIface.sret (0, bytes, g1)
  else ZIface.sret (Z.of_nat (length bytes), bytes, g1).

Lemma KR_lfr : forall r, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => KR hk r).
Proof.
  intros [bytes g1]. unfold KR.
  destruct ((length bytes =? 0)%nat); [| apply GzRunFacts.gz_lfr_ret].
  destruct (GzReadM.gz_serious g1); [apply GzRunFacts.gz_lfr_ret|].
  destruct (negb (gz_again g1 =? 0)); [| apply GzRunFacts.gz_lfr_ret].
  apply GzRunFacts.gz_lfr_bind; [apply GzRunFacts.gz_lfr_errno|].
  intros e. apply GzRunFacts.gz_lfr_bind; [apply GzReadLfrS.gz_error_h_lfr|].
  intros g2. apply GzRunFacts.gz_lfr_ret.
Qed.

 
Lemma KR_run : forall (r : list Z * gzst) kept gh,
  GzReadRun.gz_msgok (snd r) -> Permutation (gz_blks (snd r)) kept -> GzPathS.gz_path_ok (snd r) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, KR (ZHooksS.hooksS ZHooksD.G0) r gh = Prog.MRet (b, gh2)
    /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros [bytes g1] kept gh MO PE PA SW. cbn [snd] in MO, PE, PA. unfold KR.
  destruct ((length bytes =? 0)%nat);
    [| exists (Z.of_nat (length bytes), bytes, g1), gh; split; [reflexivity| split; reflexivity]].
  destruct (GzReadM.gz_serious g1); [exists (-1, bytes, g1), gh; split; [reflexivity| split; reflexivity]|].
  destruct (negb (gz_again g1 =? 0)); [| exists (0, bytes, g1), gh; split; [reflexivity| split; reflexivity]].
  assert (RUN : GzRunFacts.gz_runL 1 1 ZHooksD.G0
            (fun hk => ZIface.sbind (ZHooksS.gh_errno hk) (fun e =>
               ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e))) (fun g2 =>
                 ZIface.sret (-1, bytes, g2)))) kept (fun _ _ => True)).
  { eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 1) (j2 := 1) (R1 := fun _ k => k = kept);
      [lia | lia | lia | apply GzRunFacts.gz_runL_errno; intros; reflexivity |].
    intros e k E. subst k.
    eapply GzReadRunPf.gz_runL_bindN with (n1 := 1) (j1 := 1) (n2 := 0) (j2 := 0); [lia | lia | lia | |].
    - apply GzErrorRun.gz_error_runL; [exact MO | exact PE |].
      intros s Es b0. injection Es as <-. apply GzReadRunPf.req_ok_msg; [exact PA | apply GzReadRunPf.strerror_short].
    - intros g2 k _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
  destruct (RUN gh SW) as (a & gh' & es & E & _ & Esc & Ecf & _).
  exists a, gh'. split; [exact E| split; [exact Esc| exact Ecf]].
Qed.

 
Lemma rd_ret : ret_pc (Z_to_bv 64 (AddrPS.f_gzread + 136)) = Z_to_bv 64 (AddrPS.f_gzread + 136).
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma rd_ra_even : bv_unsigned (Z_to_bv 64 (AddrPS.f_gzread + 136)) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma rd_ret112 : ret_pc (Z_to_bv 64 (AddrPS.f_gzread + 112)) = Z_to_bv 64 (AddrPS.f_gzread + 112).
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma rd_ret188 : ret_pc (Z_to_bv 64 (AddrPS.f_gzread + 188)) = Z_to_bv 64 (AddrPS.f_gzread + 188).
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.
Lemma rd_ret208 : ret_pc (Z_to_bv 64 (AddrPS.f_gzread + 208)) = Z_to_bv 64 (AddrPS.f_gzread + 208).
Proof. apply ret_pc_even; [lia| reflexivity]. Qed.

 
Lemma rd_mkeep_trans : forall g gR g1 (L LR L1 : N -> option block) (tR : Z),
  GzReadPW2.blk_mkeep g gR L LR -> GzReadPW2.blk_mkeep gR g1 LR L1 ->
  (forall b0, In b0 (gz_blks g) -> Z.of_N b0 < tR) ->
  (forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks gR) \/ tR <= Z.of_N b0) ->
  GzReadPW2.blk_mkeep g g1 L L1.
Proof.
  intros g gR g1 L LR L1 tR K1 K2 OLD NEW b0 I0 I1.
  destruct (NEW b0 I1) as [IR|F]; [| pose proof (OLD b0 I0); lia].
  rewrite (K2 b0 IR I1). exact (K1 b0 I0 IR).
Qed.

 
Lemma gzread_m_go1 : forall (f sf : nat) len g gh,
  gz_mode g = GZ_READ -> (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false ->
  gz_again g = 1 -> 0 <= len < 2147483648 ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g gh
  = ZIface.sbind (GzErrorS.gz_msg_free_h (ZHooksS.hooksS ZHooksD.G0) g)
      (fun _ => ZIface.sbind (RM f sf len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g)) (KR (ZHooksS.hooksS ZHooksD.G0)))
      gh.
Proof.
  intros f sf len g gh HM RF HA HL.
  unfold GzReadM.gzread_m. rewrite HM, Z.eqb_refl, RF, HA. cbn [negb Z.eqb Pos.eqb].
  rewrite (proj2 (Z.leb_gt 2147483648 len) ltac:(lia)).
  unfold GzErrorS.gz_error_h at 1. unfold GzErrorS.gz_msg_free_h at 1 2.
  destruct (gz_msg_freed g) as [b|].
  - cbn [ZHooksS.gh_free ZHooksS.hooksS]. unfold ZHooksS.tramp_free, ZIface.sbind, ZIface.sret. reflexivity.
  - unfold ZIface.sbind, ZIface.sret. reflexivity.
Qed.

 
Lemma gzread_m_go0 : forall (f sf : nat) len g gh,
  gz_mode g = GZ_READ -> (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false ->
  gz_again g = 0 -> 0 <= len < 2147483648 ->
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g gh
  = ZIface.sbind (RM f sf len (ZHooksS.hooksS ZHooksD.G0) g) (KR (ZHooksS.hooksS ZHooksD.G0)) gh.
Proof.
  intros f sf len g gh HM RF HA HL.
  unfold GzReadM.gzread_m. rewrite HM, Z.eqb_refl, RF, HA. cbn [negb Z.eqb].
  rewrite (proj2 (Z.leb_gt 2147483648 len) ltac:(lia)).
  unfold ZIface.sbind at 1, ZIface.sret at 1. reflexivity.
Qed.



Lemma rd_sbind_l : forall {St A B} (m m' : ZIface.SM St A) (k : A -> ZIface.SM St B) s,
  m s = m' s -> ZIface.sbind m k s = ZIface.sbind m' k s.
Proof. intros St A B m m' k s E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

Lemma rd_sbind_ret : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s a s1,
  m s = Prog.MRet (a, s1) -> ZIface.sbind m k s = k a s1.
Proof. intros St A B m k s a s1 E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

Lemma rd_fuel_one : forall (f sf F : nat) len g gh,
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None ->
   SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX) ->
  0 <= len <= GzReadM.GZ_RD_LEN_MAX -> (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
  (GzRdSFuel.GZ_RD_SFUEL g <= F)%nat ->
  RM f sf len (ZHooksS.hooksS ZHooksD.G0) g gh = RM F F len (ZHooksS.hooksS ZHooksD.G0) g gh.
Proof.
  intros f sf F len g gh RH MO RW CP SW F2 L LF LS LS1.
  pose proof (proj1 (proj2 (proj2 (GzReadFuelSC.gz_rd_fuel_SC g gh len f sf RH MO RW CP SW F2 L LF LS)))) as E1.
  pose proof (proj1 (proj2 (proj2 (GzReadFuelSC.gz_rd_fuel_SC1 g gh len F RH MO RW CP SW F2 L LS1)))) as E2.
  exact (eq_trans E1 (eq_sym E2)).
Qed.

 
Lemma rd_msg_free_sys : forall g gh, exists u gh1,
  GzErrorS.gz_msg_free_h (ZHooksS.hooksS ZHooksD.G0) g gh = Prog.MRet (u, gh1)
  /\ ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh.
Proof.
  intros g gh. unfold GzErrorS.gz_msg_free_h. destruct (gz_msg_freed g) as [b|].
  - cbn [ZHooksS.gh_free ZHooksS.hooksS]. unfold ZHooksS.tramp_free. eexists. eexists. split; reflexivity.
  - unfold ZIface.sret. eexists. eexists. split; reflexivity.
Qed.

 


Lemma rd_skip_err0 : forall g, gz_skip (GzFlA.gz_err0 g) = gz_skip g.
Proof. intros g. reflexivity. Qed.

Lemma rd_sfuel_err0 : forall g, GzRdSFuel.GZ_RD_SFUEL (GzFlA.gz_err0 g) = GzRdSFuel.GZ_RD_SFUEL g.
Proof. intros g. unfold GzRdSFuel.GZ_RD_SFUEL. rewrite rd_skip_err0. reflexivity. Qed.

Lemma rd_go1_fuel : forall (f sf F : nat) len g gh,
  GzReadM.gz_rhinv (GzFlA.gz_err0 g) -> GzReadRun.gz_msgok (GzFlA.gz_err0 g) -> GzReadRun.gz_rdW (GzFlA.gz_err0 g) ->
  (gz_how (GzFlA.gz_err0 g) = COPY -> gz_avail_in (GzFlA.gz_err0 g) = 0) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd (GzFlA.gz_err0 g)) <> None ->
   SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX) ->
  0 <= len <= GzReadM.GZ_RD_LEN_MAX -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  (GzRdSFuel.GZ_RD_SFUEL (GzFlA.gz_err0 g) <= sf)%nat -> (GzRdSFuel.GZ_RD_SFUEL (GzFlA.gz_err0 g) <= F)%nat ->
  ZIface.sbind (GzErrorS.gz_msg_free_h (ZHooksS.hooksS ZHooksD.G0) g)
    (fun _ => ZIface.sbind (RM f sf len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g)) (KR (ZHooksS.hooksS ZHooksD.G0)))
    gh
  = ZIface.sbind (GzErrorS.gz_msg_free_h (ZHooksS.hooksS ZHooksD.G0) g)
      (fun _ => ZIface.sbind (RM F F len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g)) (KR (ZHooksS.hooksS ZHooksD.G0)))
      gh.
Proof.
  intros f sf F len g gh RH MO RW CP SW F2 L LF LS LS1.
  destruct (rd_msg_free_sys g gh) as (u & gh1 & E & S).
  rewrite (rd_sbind_ret _ (fun _ => ZIface.sbind (RM f sf len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g))
                                       (KR (ZHooksS.hooksS ZHooksD.G0))) gh u gh1 E).
  rewrite (rd_sbind_ret _ (fun _ => ZIface.sbind (RM F F len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g))
                                       (KR (ZHooksS.hooksS ZHooksD.G0))) gh u gh1 E).
  apply rd_sbind_l.
  apply rd_fuel_one; [exact RH | exact MO | exact RW | exact CP | rewrite S; exact SW | rewrite S; exact F2
                     | exact L | exact LF | exact LS | exact LS1].
Qed.

Section ReadTop.
  Context {rc : runConstT}.

   
  Definition RPOST (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p b len : Z)
      (m : mem) (g : gzst) (d : DS) : (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst (fst res))) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5
                      s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom PS)
        /\ GzZrC1.ZCPOSTC sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) lo m st' d' m' LBL'
             fc' B
        /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL'
        /\ GzStateP.gz_in_heap (Lof d' LBL') (snd res) LBL'
        /\ GzCallP.gz_bkeep d d' LBL (fun a => gzfp (Lof d LBL) p g a)
        /\ (let '(_, bytes, g') := res in
            GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC (fun _ : Z * list Z * gzst => g') p res m'
              (Lof d' LBL')
            /\ GzReadP.buf_bytes PS b bytes m' /\ GzReadPW2.blk_mkeep g g' (Lof d LBL) (Lof d' LBL')
            /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk]).


   
  Lemma rdt_frame_w : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (P : machine_state -> Prop),
    stk PS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> mem_inv PS m ->
    (forall (m0 : mem) (junk : list byte), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> wmono PS m m0 ->
       mem_inv PS m0 -> stk PS m0 lo (bv_unsigned sp - 48) ->
       rw_cells PS m0 (bv_unsigned sp - 48) (GzZrW2.zfr junk s3 s2 s1 s0 ra) ->
       evt PS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 24)) fc None m0 (seg_rom PS))) ->
    evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AddrPS.f_gzread) fc None m (seg_rom PS)).
  Proof.
    intros until P. intros ST LO MI HK.
    pose proof (bv_unsigned_in_range _ sp) as SPU. unfold bv_modulus in SPU. cbn in SPU.
    rewrite <- (Z_to_bv_bv_unsigned sp).
    exact (GzReadTopW1.rdt_frame ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
             t6 F fc m (bv_unsigned sp) lo P ST LO ltac:(lia) MI HK).
  Qed.

   
  Lemma rd_fp_below : forall (st : PState) (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) a,
    GzCallConcP.gzc_RHEAP st (LB ++ LBL) m -> gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) p g ->
    gzfp (Lof d LBL) p g a -> 0 <= a /\ a < ATOP.
  Proof.
    intros st LB LBL m d p g a RH Hrep Ha.
    destruct Hrep as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct Ha as [Hp|(b & k' & _ & _ & Ek' & Ha)].
    - destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH
                  ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek))) as (H0 & H1 & H2).
      lia.
    - destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k' RH
                  ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek'))) as (H0 & H1 & H2).
      lia.
  Qed.

   
  Lemma rd_fp_in_blks : forall (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) a,
    gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) p g ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros LB LBL m d p g a Hrep Ha.
    destruct Hrep as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct Ha as [Hp|(b & k' & _ & _ & Ek' & Ha)].
    - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia].
    - exists k'. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek')| exact Ha].
  Qed.

   
  Lemma rd_frame_kept : forall (sp tp : word) (LBx : list block) (X : Z -> Prop) (m m' : mem) (j : list byte)
      (s3 s2 s1 s0 ra : word),
    ATOP <= bv_unsigned sp - 48 -> tp = Z_to_bv 64 GzCallConcP.gzc_RATP ->
    PSpPres.rpres LBx (bv_unsigned sp - 48)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) m m' ->
    (forall a, X a -> a < bv_unsigned sp - 48 \/ bv_unsigned sp <= a) ->
    rw_cells PS m (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra).
  Proof.
    intros sp tp LBx X m m' j s3 s2 s1 s0 ra HAT Etp RP HX FR.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells
              (fun a => a < bv_unsigned sp - 48 \/ bv_unsigned sp <= a) m m' _ _ _ FR _).
    - intros a Ha Hn.
      assert (XB : ~ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a).
      { intros H. apply Hn. left.
        destruct H as [H|[H|H]].
        - assert (A : a < ATOP) by (apply (GzCallConcP.gzc_tsys_below a); left; exact H). lia.
        - assert (A : a < ATOP) by (apply (GzCallConcP.gzc_tsys_below a); right; rewrite <- Etp; exact H). lia.
        - pose proof (proj2 (GzCallConcP.gzc_sched_below a H)). lia. }
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [destruct (HX a Hx); lia| exact (XB Hx)])).
    - intros a Ha. change (Z.of_nat (cells_size (GzZrW2.zfr j s3 s2 s1 s0 ra))) with 48 in Ha. lia.
  Qed.

   
  Lemma rd_err0 : forall (st st2 : PState) (d d2 : DS) (LB LBL LBL2 : list block) (m0 m2 : mem) (p : Z) (g : gzst)
      (spk tp : word) (lo B : Z) (fc2 : bv 32),
    GzCallConcP.gzc_RHEAP st (LB ++ LBL) m0 -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL ->
    List.NoDup (map fst (DState.d_blocks d)) -> tp = Z_to_bv 64 GzCallConcP.gzc_RATP ->
    gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m0 (Lof d LBL) p g ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    GzZrC1.ZCPOSTC spk tp LB LBL (GzOpenS.gz_error_x (Lof d LBL) p g) lo m0 st2 d2 m2 LBL2 fc2 B ->
    GzCloseCalleeS.freed_post GzCallConcP.gzc_bmap d d2 LBL LBL2 (GzCloseCalleeS.msg_frees g) ->
    rw_cells PS m2 (p + 120) [c4 0] -> rw_cells PS m2 (p + 128) [c8 0] ->
    gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 (Lof d2 LBL2) p (GzFlA.gz_err0 g)
    /\ GzStateP.gz_in_heap (Lof d2 LBL2) (GzFlA.gz_err0 g) (LB ++ LBL2)
    /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d2 LBL LBL2
    /\ (forall a, gzfp (Lof d2 LBL2) p (GzFlA.gz_err0 g) a -> gzfp (Lof d LBL) p g a)
    /\ GzReadPW2.blk_mkeep g (GzFlA.gz_err0 g) (Lof d LBL) (Lof d2 LBL2)
    /\ (forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> gzfp (Lof d LBL) p g a)
    /\ DState.d_t d2 = DState.d_t d /\ DState.d_alloc_n d2 = DState.d_alloc_n d
    /\ DState.d_sched32 d2 = DState.d_sched32 d /\ DState.d_cfg d2 = DState.d_cfg d
    /\ (forall a, GzCallP.gz_in_blks (LB ++ LBL) a -> ~ gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL2) a).
  Proof.
    intros st st2 d d2 LB LBL LBL2 m0 m2 p g spk tp lo B fc2 RH R1 ND1 Etp Hrep HIH CP FPOST N120 N128.
    destruct FPOST as (FE & FL & FK & FM).
    set (F := GzCloseCalleeS.msg_frees g) in *.
    set (W := GzOpenS.gz_error_x (Lof d LBL) p g) in *.
    destruct (GzFlA.gzrep_fieldsP m0 (Lof d LBL) p g Hrep) as (pa & ma & ia & oa & _ & _ & _ & Hs & _ & Hap).
    pose proof HIH as (NDg & HIN & HINJ).
    pose proof (proj1 (NoDup_ListNoDup _) NDg) as NDg'.
    assert (Esc : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite FE; reflexivity).
    assert (Ecf : DState.d_cfg d2 = DState.d_cfg d) by (rewrite FE; reflexivity).
    assert (Eal : DState.d_alloc_n d2 = DState.d_alloc_n d) by (rewrite FE; reflexivity).
    assert (Edt : DState.d_t d2 = DState.d_t d) by (rewrite FE; reflexivity).
    assert (SB : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a).
    { intros a Ha. destruct Hs as (k & Ek & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia]. }
    assert (FREE : forall x, In x F -> gz_msg_freed g = Some x).
    { intros x Hx. unfold F, GzCloseCalleeS.msg_frees in Hx.
      destruct (gz_msg_freed g) as [b|]; [destruct Hx as [<-|[]]; reflexivity| destruct Hx]. }
    assert (LKF : forall x, ~ In x F ->
              ZHooksD.blk_lookup x (DState.d_blocks d2) = ZHooksD.blk_lookup x (DState.d_blocks d)).
    { intros x Hx. rewrite (FL x). destruct (existsb (N.eqb x) F) eqn:E; [| reflexivity].
      exfalso. apply Hx. apply existsb_exists in E. destruct E as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y. exact Hy. }
    assert (LKF0 : forall x, In x F -> ZHooksD.blk_lookup x (DState.d_blocks d2) = None).
    { intros x Hx. rewrite (FL x). replace (existsb (N.eqb x) F) with true; [reflexivity|].
      symmetry. apply existsb_exists. exists x. split; [exact Hx| apply N.eqb_refl]. }
    assert (MSGOWN : forall b, gz_msg_freed g = Some b -> In b (gz_owned g)).
    { intros b Hb. unfold gz_msg_freed in Hb. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Hb as <-. exact (in_owned_msg g bm sm EM). }
    assert (OWNB : forall b, In b (gz_owned g) -> In b (gz_blks g)).
    { intros b H. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H. }
    assert (WXe : forall a, W a -> gzfp (Lof d LBL) p g a).
    { intros a [Ha|[Ha|(b & Hb & (b0 & k & [<-|[]] & Lk & Hka))]].
      - left. lia.
      - left. lia.
      - right. exists b, k. split; [exact (OWNB b (MSGOWN b Hb))|].
        split; [exact (owned_not_self (Lof d LBL) g p b Hap Hs (MSGOWN b Hb))|]. split; [exact Lk| exact Hka]. }
    assert (NDL0 : List.NoDup (map blk_id LBL)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m0 RH) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
    assert (NFG1 : forall b, In b (gz_blks (GzFlA.gz_err0 g)) -> In b (gz_blks g) /\ ~ In b F).
    { intros b Hb. destruct (GzFpKeepP.err0_blks g None b NDg' Hb) as (Hb0 & NF). split; [exact Hb0|].
      intros HF. apply NF. exact (FREE b HF). }
    assert (MK : forall b, In b (gz_blks (GzFlA.gz_err0 g)) -> Lof d2 LBL2 b = Lof d LBL b).
    { intros b Hb. destruct (NFG1 b Hb) as (Hb0 & NF). destruct (HIN b Hb0) as (k & Ek & Ik).
      rewrite Ek. exact (FM b k NF Ek). }
    assert (AG : forall a, gzfp (Lof d LBL) p (gz_set_msg GzNoMsg g) a -> ~ (p + 120 <= a < p + 124) ->
                 ~ (p + 128 <= a < p + 136) -> m2 (wa a) = m0 (wa a)).
    { intros a Ha H1 H2.
      assert (Hin : GzCallP.gz_in_blks (LB ++ LBL) a).
      { destruct Ha as [Hp|(b & k & Hb & Hns & Lk & Hka)].
        - exact (GzZrC9c.in_blks_app_l LB LBL a (SB a Hp)).
        - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hka]. }
      assert (HnW : ~ W a).
      { intros [Hc|[Hc|(b & Hb & (b0 & k & [<-|[]] & Lk & Hka))]]; [lia| lia|].
        destruct Ha as [Hp|(b' & k' & Hb' & Hns & Lk' & Hka')].
        - destruct (Hap b k (MSGOWN b Hb) Lk); lia.
        - assert (Ho' : In b' (gz_owned (gz_set_msg GzNoMsg g))).
          { change (gz_blks (gz_set_msg GzNoMsg g)) with (gz_self g :: gz_owned (gz_set_msg GzNoMsg g)) in Hb'.
            destruct Hb' as [E|Hb']; [exfalso; apply Hns; symmetry; exact E| exact Hb']. }
          assert (Hb1 : In b' (gz_blks (GzFlA.gz_err0 g))).
          { rewrite GzFlA.gz_err0_eq.
            change (gz_blks (gz_set_msg GzNoMsg (gz_set_err 0 g))) with (gz_self g :: gz_owned (gz_set_msg GzNoMsg g)).
            right. exact Ho'. }
          destruct (GzFpKeepP.err0_blks g None b' NDg' Hb1) as (Hb0' & NF').
          assert (NE : b' <> b) by (intros E; subst b'; exact (NF' Hb)).
          assert (NEid : blk_id k' <> blk_id k).
          { intros Eid. apply NE. exact (HINJ b' b k' k Hb0' (OWNB b (MSGOWN b Hb)) Lk' Lk Eid). }
          destruct (GzCallConcP.gzc_rheap_disj st (LB ++ LBL) m0 k' k RH
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk'))
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)) NEid); lia. }
      destruct Hin as (k0 & Hk0 & Ha0).
      destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m0 k0 RH Hk0) as (B0 & _ & B2).
      pose proof (@ATOP_hi rc) as AH.
      destruct (GzCallConcP.gzc_rpres_blk (LB ++ LBL) (bv_unsigned spk)
                  (fun a => W a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a) m0 m2 a RP2
                  ltac:(lia) (ex_intro _ k0 (conj Hk0 Ha0))) as [E _]; [| exact E].
      intros [Hw|Hx]; [exact (HnW Hw)|].
      rewrite Etp in Hx. exact (GzCallConcP.gzc_heap_apart_xsys st _ m0 a RH (ex_intro _ k0 (conj Hk0 Ha0)) Hx). }
    assert (HL' : forall b0, b0 = gz_self g \/ In b0 (gz_owned (gz_set_msg GzNoMsg g)) ->
                    Lof d2 LBL2 b0 = Lof d LBL b0).
    { intros b0 [E|H0]; apply MK.
      - subst b0. unfold gz_blks. rewrite GzFlA.gz_err0_eq. left. reflexivity.
      - unfold gz_owned in H0. rewrite GzFlA.gz_err0_eq.
        change (gz_blks (gz_set_msg GzNoMsg (gz_set_err 0 g))) with (gz_self g :: tl (gz_blks (gz_set_msg GzNoMsg g))).
        right. exact H0. }
    pose proof (GzFlA.gzrep_err0 m0 m2 (Lof d LBL) (Lof d2 LBL2) p g Hrep HL' AG N120 N128) as Hrep2.
    assert (HIH2 : GzStateP.gz_in_heap (Lof d2 LBL2) (GzFlA.gz_err0 g) (LB ++ LBL2)).
    { split; [| split].
      - apply (proj2 (NoDup_ListNoDup _)). apply GzFlB.blks_nodup_err0. exact NDg'.
      - intros b Hb. pose proof (GzFlB.blks_err0_sub g b Hb) as Hb0. destruct (HIN b Hb0) as (k & Ek & Ik).
        exists k. rewrite (MK b Hb). split; [exact Ek|].
        apply in_or_app. right. exact (LibBlkMap.bmap_In _ _ _ _ (eq_trans (MK b Hb) Ek)).
      - intros b1 b2 k1 k2 H1 H2 E1 E2 Eid.
        rewrite (MK b1 H1) in E1. rewrite (MK b2 H2) in E2.
        exact (HINJ b1 b2 k1 k2 (GzFlB.blks_err0_sub g b1 H1) (GzFlB.blks_err0_sub g b2 H2) E1 E2 Eid). }
    assert (LK2 : GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d2 LBL LBL2).
    { intros x e k Ld0 Ld2 Bk.
      apply (FK k (LibBlkMap.bmap_In _ _ _ _ Bk)).
      intros b Hb Eb.
      assert (Exb : x = b) by exact (GzFpResultInstP.bmap_inj (DState.d_blocks d) LBL x b k R1 ND1 NDL0 Bk Eb).
      subst b. rewrite (LKF0 x Hb) in Ld2. discriminate. }
    assert (KP : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                 gz_msg_freed g <> Some x -> ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
    { intros x e L0 NF. rewrite (LKF x); [exact L0|]. intros HF. apply NF. exact (FREE x HF). }
    assert (HIHL : GzStateP.gz_in_heap (Lof d LBL) g LBL).
    { split; [exact NDg| split; [| exact HINJ]].
      intros b Hb. destruct (HIN b Hb) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)]. }
    assert (HIH2L : GzStateP.gz_in_heap (Lof d2 LBL2) (GzFlA.gz_err0 g) LBL2).
    { destruct HIH2 as (ND2' & HIN2 & HINJ2). split; [exact ND2'| split; [| exact HINJ2]].
      intros b Hb. destruct (HIN2 b Hb) as (k & Ek & _). exists k. split; [exact Ek| exact (LibBlkMap.bmap_In _ _ _ _ Ek)]. }
    assert (FP2 : forall a, gzfp (Lof d2 LBL2) p (GzFlA.gz_err0 g) a -> gzfp (Lof d LBL) p g a).
    { intros a Ha.
      exact (GzFpKeepP.gzfp_keep_err0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP LibBlkMap.lbl_rel
               LibBlkMap.bmap GzBmapLawsInstP.bmap_lookup_inst GzBmapLawsInstP.rheap_nodup_P
               d d2 LB LBL LBL2 st2 m2 p g None a R1 LR2 RH2 HIHL HIH2L LK2 KP Ha). }
    refine (conj Hrep2 (conj HIH2 (conj LK2 (conj FP2 (conj _ (conj WXe (conj Edt (conj Eal (conj Esc (conj Ecf _)))))))))).
    - intros b0 Ib Ib2. exact (MK b0 Ib2).
    - intros a (k & Hk & Ha) Hnf. exists k. split; [| exact Ha].
      apply in_app_or in Hk. destruct Hk as [Hk|Hk]; [apply in_or_app; left; exact Hk|].
      apply in_or_app. right. apply (FK k Hk).
      intros b Hb Eb. apply Hnf.
      pose proof (FREE b Hb) as Fb.
      right. exists b, k. split; [exact (OWNB b (MSGOWN b Fb))|].
      split; [exact (owned_not_self (Lof d LBL) g p b Hap Hs (MSGOWN b Fb))|]. split; [exact Eb| exact Ha].
  Qed.

   
  Lemma rd_leave_of_bkeep : forall (d d1 : DS) (LBL LBL1 : list block) (X : Z -> Prop),
    GzCallP.gz_bkeep d d1 LBL X -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d1 LBL LBL1 ->
    LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    forall k, In k LBL -> In k LBL1 \/ (forall x, blk_addr k <= x < blk_addr k + blk_size k -> X x).
  Proof.
    intros d d1 LBL LBL1 X BK LK R ND k Hk.
    destruct (GzReadTopK.rd_bmap_of_in _ _ k R ND Hk) as (x & e & Ex & Ee & Ebm).
    destruct (BK x e Ex) as [Hx1|H1].
    - left. exact (LK x e k Ex Hx1 Ebm).
    - right. intros a Ha. exact (H1 k Hk (eq_sym Ee) a Ha).
  Qed.

  Variables (Dx Dr DE : Z).
  Hypothesis HDx : 48 <= Dx.
  Hypothesis HDr0 : 0 <= Dr.
  Hypothesis HDr : Dr + 48 <= Dx.
   
  Hypothesis HDE : 48 + RFREE_STACKP <= DE.
  Hypothesis HDEx : DE + 48 <= Dx.
   
  Hypothesis HREAD : @GzReadPW2.gz_read_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_read Dr.
  Hypothesis HRUN : GzReadRun.gz_read_runW_stmt.
   
  Hypothesis HSTR : GzStrErrCalleeS.strerror_gz_spec_S_stmt PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 AddrPS.f_strerror.
   
  Hypothesis HERRS : @GzOpenS.gz_error_spec_s_stmtD rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok (fun _ _ => True) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
    AddrPS.f_gz_error GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC DE.

  

  Lemma step_read : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp gp tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (w1 : word) (b len : Z) (f sf : nat)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m0 : mem)
      (mR : mem) (stR : PState) (dR : DS) (LBLR : list block) (fcR : bv 32) (gR : gzst) (Xk : Z -> Prop)
      (t0 t1 t2 a3 a4 a5 a6 a7 S2 S3 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    GzZrC0.ZCPRE Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> wmono PS m m0 ->
    bv_unsigned w1 = b -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
    (GzRdSFuel.GZ_RD_SFUEL gR <= sf)%nat -> 0 < p -> p + 248 <= 2^47 ->
    (forall a, GzReadP.in_buf b len a -> (a < bv_unsigned sp - Dx \/ bv_unsigned sp <= a) /\ a < B) ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBLR) (bv_unsigned sp - 48) a) ->
    GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL Xk lo m0 stR dR mR LBLR fcR B ->
    (forall a, Xk a -> gzfp (Lof d LBL) p g a) ->
    GzCallP.gz_lkeep GzCallConcP.gzc_bmap d dR LBL LBLR ->
    DState.d_alloc_n d <= DState.d_alloc_n dR ->
    rw_cells PS mR (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra) ->
    (forall a, gzfp (Lof dR LBLR) p gR a -> gzfp (Lof d LBL) p g a) ->
    GzReadPW2.blk_mkeep g gR (Lof d LBL) (Lof dR LBLR) ->
    (forall b0, In b0 (gz_blks g) -> Z.of_N b0 < DState.d_alloc_n dR) ->
    GzZrC0.ZCPRE Dr GzReadPW2.GZREAD_TICKS_W mR stR dR LB LBLR (Z_to_bv 64 (AddrPS.f_gzread + 136))
      (Z_to_bv 64 (bv_unsigned sp - 48)) tp fcR lo B ->
    gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mR (Lof dR LBLR) p gR ->
    GzStateP.gz_in_heap (Lof dR LBLR) gR (LB ++ LBLR) ->
    GzReadM.gz_rhinv gR -> GzReadRun.gz_wq gR -> GzReadRun.gz_ui gR -> GzReadRun.gz_msgok gR ->
    GzReadRun.gz_rdWB gR -> (gz_how gR = COPY -> gz_avail_in gR = 0) ->
    (gz_how gR <> COPY -> gz_eof gR <> 0 -> gz_again gR = 0 \/ gz_avail_in gR = 0) -> GzBoundS.gz_bndU gR ->
    (gz_size gR = 0 -> gz_how gR = LOOK /\ gz_again gR = 0) ->
    GzReadPW2.rd_f2s gR dR ->
    GzReadP.buf_pre PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp p gR b len mR (Lof dR LBLR) tp ->
    (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) -> 0 < b ->
    (forall m1 m2 : mem, GzCallConcP.gzc_prelro0 m1 ->
       (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcP.gzc_prelro0 m2) ->
    GzZrC0.ZCPRE (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B ->
    DState.d_alloc_n dR <= DState.d_alloc_n d ->
    DState.d_sched32 dR = DState.d_sched32 d -> DState.d_cfg dR = DState.d_cfg d ->
    (forall a, gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    GzCallP.gz_bkeep d dR LBL Xk ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) -> GzKeepSeqP.gz_oldkeep d dR ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (RM f sf len hk gR) (KR hk)) dR)
      stR (RPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p b len m g d)
      (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 (-1))
               (Z_to_bv 64 p) (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_read) fcR None mR (seg_rom PS)).
  Proof.
    intros m st d LB LBL ra sp gp tp fc lo B p g w1 b len f sf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m0
      mR stR dR LBLR fcR gR Xk t0 t1 t2 a3 a4 a5 a6 a7 S2 S3 t3 t4 t5 t6 F
      PRE MU WM Hb Hrange Hf Hsf Hp HPH HW HWCR CPR XKS LKR AMR FRR FPR MKR OLD PRER HrepR HIHR
      HRH HWQ HUI HMO HWB HCOPY HEA HBND HSZ HdR HBPR HLOCR Hb0 HPRL PRE1 HALR ESR ECR HFPB HBK0 HIH0 HOK0.
     
    destruct (GzZrC1b.zcpre_mem Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP].
    destruct DP as (RH & LR0 & ND0d & _ & HSPB & _ & _ & _ & HAT & _).
    assert (NDB0 : List.NoDup (map blk_id LBL)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    destruct XP as (Etp & _ & _ & _ & HB47 & _ & _ & _ & _ & _ & _ & IDS0).
    destruct IDS0 as (LT0 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (ATS : ATOP <= bv_unsigned sp - 48) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (apply unsigned_lit; lia).
     
    pose proof PRER as [DPR XPR].
    destruct DPR as (RHR & LRR & _).
    destruct XPR as (_ & _ & _ & _ & _ & _ & _ & _ & AN0R & BudR & _ & IDSR).
    unfold GzReadPW2.GZREAD_TICKS_W in BudR.
    destruct IDSR as (LTR & NDR).
    pose proof (proj1 (proj2 HdR)) as SWR.
    pose proof HIHR as (NDg & HINg & _).
    assert (NDown : List.NoDup (gz_blks gR)) by exact (proj1 (NoDup_ListNoDup _) NDg).
    assert (INCLown : incl (gz_blks gR) (map fst (DState.d_blocks dR))).
    { intros b0 Ib0. destruct (HINg b0 Ib0) as (k & Ek & _). exact (GzZrC9h.bmap_key9 _ _ _ _ Ek). }
    assert (NDLR : List.NoDup (map blk_id LBLR)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P stR (LB ++ LBLR) mR RHR) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    assert (W1 : forall a, GzReadP.in_buf b len a ->
              (a < bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) - Dr
               \/ bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) <= a) /\ a < B).
    { intros a Ha. rewrite Espk. destruct (HW a Ha) as [H1 H2]. split; [destruct H1; [left|right]; lia | exact H2]. }
    assert (W2 : forall a, GzReadP.in_buf b len a ->
              GzCallConcP.gzc_rclient (LB ++ LBLR) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48))) a)
      by (intros a Ha; rewrite Espk; exact (HWCR a Ha)).
     
    pose (F1 := Nat.max f sf).
    assert (HF1 : (GzReadM.GZ_RD_FUEL <= F1)%nat) by exact (Nat.le_trans _ _ _ Hf (Nat.le_max_l f sf)).
    assert (HF2 : (GzRdSFuel.GZ_RD_SFUEL gR <= F1)%nat) by exact (Nat.le_trans _ _ _ Hsf (Nat.le_max_r f sf)).
    apply (GzErrNullP.zliftS_run_eq _ (fun hk => ZIface.sbind (RM F1 F1 len hk gR) (KR hk)) dR stR _ _).
    { cbv beta. apply rd_sbind_l.
      exact (rd_fuel_one f sf F1 len gR (ZHooksS.gs0 dR) HRH HMO (conj HWB (conj HWQ HUI)) HCOPY SWR (proj1 HdR)
               Hrange Hf Hsf HF2). }
    eapply (GzCalleeSeqE.callee_seq_ke PS (fun hk => RM F1 F1 len hk gR) (fun r hk => KR hk r) (fun _ => 8) 8 8 (gz_blks gR)
              (GzReadRun.rrelW gR) dR stR _ _ _
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                 (HRUN gR F1 len ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia) (conj HRH HMO)
                    (conj HWB (conj HWQ HUI))))
              (fun _ => Z.le_refl 8) (fun r => KR_lfr r)
              (fun r kept gh R SWg => KR_run r kept gh (proj2 (proj1 (proj1 R))) (proj1 (proj2 (proj1 R)))
                                        (GzReadM.gz_rhinv_path (snd r) (proj1 (proj1 (proj1 R)))) SWg)
              SWR NDown INCLown NDR LTR AN0R ltac:(lia)).
    - pose proof (HREAD p gR w1 (Z_to_bv 64 len) b len Hb
                    ltac:(apply unsigned_lit; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia) Hrange F1 F1 HF1 HF2) as HR.
      unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD in HR.
      assert (Ep : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
      exact (HR dR stR LB LBLR mR (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp
               t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 S2 S3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fcR lo B
               (conj Ep (conj eq_refl eq_refl)) PRER HrepR HIHR
               (conj HRH (conj HWQ (conj HUI (conj HMO (conj HWB (conj HCOPY (conj HEA (conj HBND HSZ)))))))) HdR
               (conj HBPR (conj HLOCR (conj Hb0 HPRL))) W1 W2).
    - intros [bytes g1] es d1 st1 ms1 gh1 Erun1 Eerr1 Eids1 RW EVO Ent Ean1 Esc1 Ecf1 SW1 OKP HQ1.
      cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m1
                       & LBL1 & Ems & CP2 & LK2 & HIH1 & HBK1 & HQ2).
      subst ms1.
      destruct HQ2 as (HP2 & BB2 & MK2 & WC2 & HLEN).
      cbn [fst snd] in *.
      pose proof CP2 as [DP2 _]. destruct DP2 as (MI1 & ST1 & _ & RH1 & LR1 & RP2 & _).
      rewrite Espk in ST1, RP2.
      assert (FR1 : rw_cells PS m1 (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra)).
      { apply (rd_frame_kept sp tp (LB ++ LBLR) (fun a => gzfp (Lof dR LBLR) p gR a \/ GzReadP.in_buf b len a)
                 mR m1 j s3 s2 s1 s0 ra ltac:(lia) Etp RP2); [| exact FRR].
        intros a [Ha|Ha].
        - left. destruct (rd_fp_below stR LB LBLR mR dR p gR a RHR HrepR Ha). lia.
        - destruct (HW a Ha) as [[H1|H1] _]; [left; lia| right; lia]. }
      destruct RW as ((HRE1 & PE1 & SE1) & RDW1).
      assert (NEW : forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks gR) \/ DState.d_alloc_n dR <= Z.of_N b0).
      { intros b0 Ib0. apply (Permutation_in _ PE1) in Ib0.
        exact (GzFlC10.fl_kept_fresh es (DState.d_alloc_n dR) (gz_blks gR) b0 ltac:(lia) ltac:(lia) EVO Ib0). }
      pose proof (rd_mkeep_trans g gR g1 _ _ _ (DState.d_alloc_n dR) MKR MK2 OLD NEW) as MK.
      pose proof (GzZrC1.cpost_trans (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL LBLR LBL1 Xk
                    (fun a => gzfp (Lof dR LBLR) p gR a \/ GzReadP.in_buf b len a) lo B m0 mR m1 stR st1 dR d1 fcR fc'
                    CPR CP2) as CP.
      pose proof (GzKeepSeqP.gz_lkeep_trans d dR d1 LBL LBLR LBL1 LKR LK2 OKP LT0 AMR LR0 LRR NDLR) as LK.
       
      pose proof (GzReadTopK.rd_bkeep_trans d dR d1 LBL LBLR Xk
                    (fun a => gzfp (Lof dR LBLR) p gR a) HBK0 LKR HBK1 LR0 ND0d NDB0) as BKc.
      assert (BKF : GzCallP.gz_bkeep d d1 LBL (fun a => gzfp (Lof d LBL) p g a)).
      { apply (GzReadTopE.rd_bkeep_mono d d1 LBL _ _ BKc). intros k _ Hall a Ha.
        destruct (Hall a Ha) as [Hx|Hx]; [exact (XKS a Hx)| exact (FPR a Hx)]. }
      assert (HXF : forall a, (Xk a \/ (gzfp (Lof dR LBLR) p gR a \/ GzReadP.in_buf b len a)) ->
                (gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) \/ bv_unsigned sp - 48 <= a < bv_unsigned sp)
        by (intros a [Ha|[Ha|Ha]]; left; [left; exact (XKS a Ha) | left; exact (FPR a Ha) | right; exact Ha]).
      unfold KR.
      destruct ((length bytes =? 0)%nat) eqn:EL.
      +  
        apply Nat.eqb_eq in EL.
        assert (EZ : Z.of_nat (length bytes) = 0) by (rewrite EL; reflexivity).
        pose proof HP2 as ((Hrep1 & HRH1) & _).
        pose proof Hrep1 as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                             & zr2 & _ & Hc1 & L1 & L2 & L3 & L4 & Hr1 & _).
        destruct (rd_ranges g1 Hr1) as (_ & HEr1 & _).
        destruct (GzReadM.gz_serious g1) eqn:ES.
        *  
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 _ _)). apply implM_ret.
          rewrite rd_ret. unfold GzReadP.wz. rewrite EZ.
          destruct (rd_serious_ne g1 ES) as (N0 & N5).
          apply (GzReadTopW1.rdt_back_zero_ser (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48))
                   gp tp u0 u1 u2 (Z_to_bv 64 (-1)) ua1 ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                   u3 u4 u5 u6 F' fc' m1 p g1 pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                   Hp HPH HEr1 N0 N5 Hc1 L1 L2 L3 L4).
          intros a0' a1'.
          eapply evt_mono.
          { apply (GzReadTopC.rd_exit Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 j m0 _ (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a)
                     (-1) m1 st1 d1 LBL1 fc' (Z_to_bv 64 (AddrPS.f_gzread + 136)) u0 u1 u2
                     (Z_to_bv 64 p) a0' a1' ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 u3 u4 u5 u6 F'
                     (fun m' LBL' => GzStateP.gz_in_heap (Lof d1 LBL') g1 LBL' /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                       (fun _ : Z * list Z * gzst => g1) p (-1, bytes, g1) m' (Lof d1 LBL')
                                     /\ GzReadP.buf_bytes PS b bytes m'
                                     /\ GzReadPW2.blk_mkeep g g1 (Lof d LBL) (Lof d1 LBL')
                                     /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk])
                     PRE HDx MU WM CP FR1 HXF LK ltac:(lia)
                     (conj HIH1 (conj HP2 (conj BB2 (conj MK WC2))))). }
          intros ms' (t0' & t1' & t2' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'' & fc''
                      & m' & LBL' & E & CPf & LKf & HQf).
          exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'', fc'', m', LBL'.
          split; [exact E|]. split; [exact CPf|]. split; [exact LKf|]. split; [exact (proj1 HQf)|].
          split; [exact BKF| exact (proj2 HQf)].
        * destruct (negb (gz_again g1 =? 0)) eqn:EA.
          --  
             apply Bool.negb_true_iff in EA. apply Z.eqb_neq in EA.
             assert (HA1 : gz_again g1 = 1).
             { destruct (rd_rhinv_facts g1 HRH1) as ([A0|A1] & _); [contradiction| exact A1]. }
             assert (HE01 : gz_err g1 = 0 \/ gz_err g1 = -5).
             { unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in ES.
               destruct (Z.eqb_spec (gz_err g1) 0) as [E0|N0]; [left; exact E0|].
               destruct (Z.eqb_spec (gz_err g1) (-5)) as [E5|N5]; [right; exact E5|]. cbn in ES. discriminate. }
              
             assert (HER1 : -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31).
             { rewrite Eerr1.
               exact (GzRdErrno.gz_read_errno ZHooksD.G0 F1 F1 F1 F1 len gR (ZHooksS.gs0 dR) (bytes, g1) gh1 (proj2 (proj2 HdR)) Erun1). }
             set (E1 := DslZlibS.zt_errno (DState.d_t d1)) in *.
              
             apply (GzErrNullP.zliftS_run_eq _
                      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m E1)))
                                   (fun g2 => ZIface.sret (-1, bytes, g2))) d1 st1 _ _).
             { cbv beta iota.
               exact (rd_sbind_ret (ZHooksS.gh_errno (ZHooksS.hooksS ZHooksD.G0)) _ (ZHooksS.gs0 d1) E1 (ZHooksS.gs0 d1)
                        eq_refl). }
             refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
             rewrite rd_ret. unfold GzReadP.wz. rewrite EZ.
              
             pose proof CP2 as [DP2e _]. destruct DP2e as (_ & _ & _ & _ & _ & _ & _ & HEC1 & _).
             assert (HEW : rw_cells PS m1 (bv_unsigned tp + -164) [C4 (Z_to_bv 64 E1)]).
             { match type of HEC1 with rw_cells _ _ ?A _ =>
                 replace (bv_unsigned tp + -164) with A by (unfold SysStep.errno_addr; lia) end.
               exact HEC1. }
             apply (GzReadTopW1.rdt_back_zero_eno (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48))
                      gp tp u0 u1 u2 (Z_to_bv 64 (-1)) ua1 ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                      u3 u4 u5 u6 (Z_to_bv 64 E1) F' fc' m1 p g1 pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1
                      zr2 _ Hp HPH HE01 HA1 Hc1 L1 L2 L3 L4 HEW).
             intros s0' a1'.
             rewrite (rd_sx32_s32 E1 HER1).
              
             pose proof PRE1 as [DP1 XP1]. destruct DP1 as (RH0 & _). destruct XP1 as (_ & _ & _ & _ & _ & PR0 & _).
             pose proof PRE as [_ XPb]. destruct XPb as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hbud & _).
             unfold GzReadPW2.GZREADX_TICKS_W in Hbud.
             pose proof CP as [DPc _]. destruct DPc as (_ & _ & _ & _ & _ & RPc & _).
             rewrite Espk in RPc.
             assert (PR1 : GzCallConcP.gzc_prelro0 m1).
             { apply (GzReadTopN.rd_prelro_buf st (LB ++ LBL) (bv_unsigned sp - 48)
                        (fun a => Xk a \/ gzfp (Lof dR LBLR) p gR a) b len m0 m1 PR0 RH0).
               - intros a [Ha|Ha]; apply HFPB; [exact (XKS a Ha)| exact (FPR a Ha)].
               - rewrite Etp in RPc.
                 eapply (PSpPres.rpres_weaken _ _ _ _ _ _ m0 m1 RPc); [lia| intros b0 Hb0'; exact Hb0'|].
                 intros a [[Ha|[Ha|Ha]]|Ha]; [left; left; left; exact Ha| left; left; right; exact Ha
                                              | left; right; exact Ha| right; exact Ha].
               - exact HPRL. }
             assert (HXT1 : forall i, 0 <= i < 8 ->
                       ~ (Xk (bv_unsigned tp - 48 + i) \/ (gzfp (Lof dR LBLR) p gR (bv_unsigned tp - 48 + i)
                                                           \/ GzReadP.in_buf b len (bv_unsigned tp - 48 + i)))).
             { intros i Hi.
               pose proof (GzZrC9a.tls_off st (LB ++ LBL) m0 (fun a => gzfp (Lof d LBL) p g a) tp RH0 Etp HFPB i Hi) as T.
               intros [Ha|[Ha|Ha]]; [exact (T (XKS _ Ha)) | exact (T (FPR _ Ha)) |].
               unfold GzReadP.in_buf in Ha. exact (HLOCR _ Ha ltac:(lia)). }
             assert (EAN1 : DState.d_alloc_n d1 = DState.d_alloc_n dR + Z.of_nat (GzRunS.gz_ntick es)).
             { rewrite Ean1. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; lia. }
             assert (ALD1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by lia.
             assert (ALB1 : DState.d_alloc_n d1 + GzOpenS.GZERROR_TICKS < 2^31) by (unfold GzOpenS.GZERROR_TICKS; lia).
             assert (PRES : GzZrC0.ZCPRE 0 0 m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrPS.f_gzread + 188))
                              (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc' lo B).
             { apply (GzReadTopN.zpre_next_pr (Dx - 48) 0 0 0 m0 st d LB LBL ra (Z_to_bv 64 (AddrPS.f_gzread + 188))
                        (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B _ st1 d1 m1 LBL1 fc' PRE1 CP PR1 HXT1);
                 [clear - HDx; lia| vm_compute; reflexivity | congruence | congruence | exact ALD1
                 | clear - ALB1; unfold GzOpenS.GZERROR_TICKS in ALB1; lia]. }
              
             eapply evt_mono.
             { exact (HSTR (Z_to_bv 64 (AddrPS.f_gzread + 188)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 s0'
                        (Z_to_bv 64 p) (Z_to_bv 64 E1) a1' ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                        u3 u4 u5 u6 F' fc' m1 st1 d1 LB LBL1 E1 lo B eq_refl HER1 PRES). }
             intros ms' (w & a1'' & a2'' & Ems' & CPS & RO).
             subst ms'.
             refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
             rewrite rd_ret188.
             apply (GzReadTopW1.rdt_back_str (Z_to_bv 64 (AddrPS.f_gzread + 188)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp
                      u0 u1 u2 s0' (Z_to_bv 64 p) w a1'' a2'' ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                      u3 u4 u5 u6 F' fc' m1 _).
             apply evt_done.
              
             set (S1 := StrError.strerror_m E1) in *.
             assert (PREG : GzZrC0.ZCPRE DE GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrPS.f_gzread + 208))
                              (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc' lo B).
             { apply (GzReadTopN.zpre_next_pr (Dx - 48) 0 DE GzOpenS.GZERROR_TICKS m0 st d LB LBL ra
                        (Z_to_bv 64 (AddrPS.f_gzread + 208)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B _ st1 d1 m1
                        LBL1 fc' PRE1 CP PR1 HXT1);
                 [clear - HDEx; lia| vm_compute; reflexivity | congruence | congruence | exact ALD1 | exact ALB1]. }
             pose proof PREG as [DPG XPG].
             destruct DPG as (RHG & LRG & NDG & _).
             destruct XPG as (_ & _ & _ & _ & _ & _ & _ & _ & ANG & BudG & _ & IDSG).
             destruct IDSG as (LTG & _).
             pose proof HIH1 as (NDg1 & HINg1 & _).
             assert (NDown1 : List.NoDup (gz_blks g1)) by exact (proj1 (NoDup_ListNoDup _) NDg1).
             assert (INCLown1 : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
             { intros b0 Ib0. destruct (HINg1 b0 Ib0) as (k & Ek & _). exact (GzZrC9h.bmap_key9 _ _ _ _ Ek). }
             eapply (GzCalleeSeqE.callee_seq_ke PS (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some S1))
                       (fun g2 hk => ZIface.sret (-1, bytes, g2)) (fun _ => 1) 1 1 (gz_blks g1)
                       (fun g2 kept => Permutation (gz_blks g2) kept
                                       /\ exists alloc, g2 = gz_error_m g1 ZIface.Z_ERRNO (Some S1) alloc)
                       d1 st1 _ _ _
                       (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
                          (GzErrorRun.gz_error_runL ZHooksD.G0 g1 ZIface.Z_ERRNO (Some S1) (gz_blks g1) (proj2 HRE1)
                             (Permutation_refl _)
                             ltac:(intros s Es b0; injection Es as <-; apply GzReadRunPf.req_ok_msg;
                                   [exact (GzReadM.gz_rhinv_path g1 HRH1)| apply GzReadRunPf.strerror_short])))
                       (fun _ => Z.le_refl 1) ltac:(intros g2; apply GzRunFacts.gz_lfr_ret)
                       ltac:(intros g2 kept gh _ _; exists (-1, bytes, g2), gh; split; [reflexivity| split; reflexivity])
                       SW1 NDown1 INCLown1 NDG LTG ANG ltac:(unfold GzOpenS.GZERROR_TICKS in BudG; lia)).
             ++ refine (HERRS (Z_to_bv 64 (AddrPS.f_gzread + 208)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2
                          (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 (-1)) w ua3 ua4 ua5 ua6 ua7 S2 S3
                          s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m1 st1 d1 LB LBL1 p g1 ZIface.Z_ERRNO (Some S1) lo B
                          ltac:(apply unsigned_lit; lia) ltac:(vm_compute; reflexivity)
                          ltac:(unfold gz_s32, ZIface.Z_ERRNO; lia)
                          _ (GzReadM.gz_rhinv_path g1 HRH1) Hrep1 HIH1 PREG).
                 
                cbv iota beta.
                destruct RO as (Rw0 & Rwhi & Rbytes & Rchars & Rlen & Rro & slack & Rslack & Rsl).
                split; [unfold GzOpenS.cstr, GzCallP.cstr_at; split; [exact Rbytes| split; [exact Rchars| exact I]]|].
                split; [exact Rw0|]. split; [exact Rlen|].
                exists slack. split; [unfold GzOpenS.msg_slack; split; [exact Rslack| clear - Rsl; lia]|].
                split; [unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro; intros x Hx; right; apply Rro;
                        clear - Hx Rsl; lia|].
                split; [| clear - Rwhi Rsl; lia].
                intros x Hx HX.
                assert (ROx : Mem.ro_addr PS (Z_to_bv 64 x) = true) by (apply Rro; clear - Hx Rsl; lia).
                rewrite DPSImg.p_ro_addr in ROx. rewrite unsigned_lit in ROx by (clear - Hx Rw0 Rwhi Rsl; lia).
                apply andb_prop in ROx. destruct ROx as [R1 R2]. apply Z.leb_le in R1. apply Z.ltb_lt in R2.
                pose proof Hrep1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS1 & _).
                destruct HS1 as (kS1 & EkS1 & AkS1 & SkS1).
                assert (INB : exists k, In k (LB ++ LBL1) /\ blk_addr k <= x < blk_addr k + blk_size k).
                { destruct HX as [H|[H|(b0 & Eb0 & b1 & k & Hb1 & Ek & Hxk)]].
                  - exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS1)|
                                        clear - H AkS1 SkS1; lia].
                  - exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS1)|
                                        clear - H AkS1 SkS1; lia].
                  - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Hxk]. }
                destruct INB as (k & Hk & Hxk).
                pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RHG Hk) as (_ & _ & _ & _ & R5).
                clear - R1 R2 Hxk R5. lia.
             ++ intros g2 es2 d2 st2 ms2 gh2 Erun2 Eerr2 Eids2 RR2 EVO2 Ent2 Ean2 Esc2 Ecf2 SW2 OKP2 HQ2.
                destruct RR2 as (PE2 & alloc2 & Eg2).
                destruct HQ2 as (F2 & fc2 & _ & HQP & LKP2).
                destruct HQP as (t0' & t1' & t2' & a0' & a1''' & a2''' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                 & m2 & LBL2 & Ems2 & CPE & BKE & LKE & Hrep2 & HIH2).
                subst ms2.
                apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d2 st2 _ _)). apply implM_ret.
                cbv beta iota.
                rewrite rd_ret208.
                apply GzReadTopW1.rdt_back_err2.
                 
                pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH1) as NDA1. rewrite map_app in NDA1.
                pose proof (NoDup_app_remove_l _ _ NDA1) as NDB1.
                pose proof CP as [DPc' _]. destruct DPc' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LEAVEc).
                assert (EAL1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by lia.
                 
                assert (HWIN : forall a, GzOpenS.gz_error_x (Lof d1 LBL1) p g1 a ->
                          (Xk a \/ gzfp (Lof dR LBLR) p gR a)
                          \/ (~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr (LB ++ LBL)
                                  (bv_unsigned sp - 48) a
                              /\ ~ GzCallP.gz_in_blks LBL a)).
                { intros a Ha.
                  apply (GzReadTopE.rd_errx_drop st1 d d1 LB LBL LBL1 m1 (bv_unsigned sp - 48) p (DState.d_alloc_n d) g1
                           _ a RH1 LR0 ND0d LR1 LT0 BKc (rd_leave_of_bkeep d d1 LBL LBL1 _ BKc LK LR0 ND0d));
                    [| | exact ATS| exact Ha].
                  - intros x Hx. right. left. clear - Hx. lia.
                  - intros b0 Eb0.
                    pose proof (GzReadTopE.rd_freed_in_blks g1 b0 Eb0) as Ib0.
                    destruct (NEW b0 Ib0) as [IR|IF]; [left| right; lia].
                    intros k Ek x Hx. right. right.
                    exists b0, k. split; [exact IR|]. split.
                    + intros Eself. rewrite <- SE1 in Eself.
                      destruct (GzFlA.gzrep_fieldsP m1 (Lof d1 LBL1) p g1 Hrep1)
                        as (_ & _ & _ & _ & _ & _ & _ & HS1' & _ & Hap1).
                      unfold gz_msg_freed in Eb0.
                      destruct (gz_msg g1) as [|bm sm] eqn:EM1; [discriminate Eb0|].
                      destruct (gz_err g1 =? Z_MEM_ERROR); [discriminate Eb0|]. injection Eb0 as <-.
                      exact (owned_not_self (Lof d1 LBL1) g1 p bm Hap1 HS1' (in_owned_msg g1 bm sm EM1) Eself).
                    + split; [rewrite <- (MK2 b0 IR Ib0); exact Ek| exact Hx]. }
                 
                pose proof (GzZrC1.cpost_trans (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL LBL1 LBL1 _ (fun _ => False) lo B
                              m0 m1 m1 st1 st1 d1 d1 fc' fc' CP CPS) as CPa.
                pose proof (GzZrC1.cpost_trans (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL LBL1 LBL2 _ _ lo B
                              m0 m1 m2 st1 st2 d1 d2 fc' fc2 CPa CPE) as CPb.
                assert (CPc : GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL
                                (fun a => (Xk a \/ (gzfp (Lof dR LBLR) p gR a \/ GzReadP.in_buf b len a)) \/ False)
                                lo m0 st2 d2 m2 LBL2 fc2 B).
                { apply (GzZrC1.cpost_shrink _ _ _ _ _ _ _ _ _ m0 m2 _ _ _ CPb).
                  intros a Ha. rewrite Espk. destruct (HWIN a Ha) as [[H|H]|H];
                    [left; left; left; exact H| left; left; right; left; exact H| right; exact H]. }
                 
                pose proof CPE as [DPE _]. destruct DPE as (_ & _ & _ & _ & _ & RPE & _).
                rewrite Espk in RPE.
                pose proof Hrep1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS1 & _).
                destruct HS1 as (kS1 & EkS1 & AkS1 & SkS1).
                assert (GXB : forall a, GzOpenS.gz_error_x (Lof d1 LBL1) p g1 a ->
                          exists k, In k (LB ++ LBL1) /\ blk_addr k <= a < blk_addr k + blk_size k).
                { intros a HX. destruct HX as [H|[H|(b0 & Eb0 & b1 & k & Hb1 & Ek & Hxk)]].
                  - exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS1)|
                                        clear - H AkS1 SkS1; lia].
                  - exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS1)|
                                        clear - H AkS1 SkS1; lia].
                  - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Hxk]. }
                assert (FR2 : rw_cells PS m2 (bv_unsigned sp - 48) (GzZrW2.zfr j s3 s2 s1 s0 ra)).
                { apply (rd_frame_kept sp tp (LB ++ LBL1) (GzOpenS.gz_error_x (Lof d1 LBL1) p g1) m1 m2 j s3 s2 s1 s0 ra
                           ATS Etp RPE); [| exact FR1].
                  intros a Ha. left. destruct (GXB a Ha) as (k & Hk & Hak).
                  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RH1 Hk) as (_ & _ & _ & R4 & _).
                  clear - Hak R4 ATS. lia. }
                assert (HXF2 : forall a, ((Xk a \/ (gzfp (Lof dR LBLR) p gR a \/ GzReadP.in_buf b len a)) \/ False) ->
                          (gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) \/ bv_unsigned sp - 48 <= a < bv_unsigned sp)
                  by (intros a [Ha|[]]; exact (HXF a Ha)).
                pose proof (GzKeepSeqP.gz_lkeep_trans d d1 d2 LBL LBL1 LBL2 LK LKE OKP2 LT0 EAL1 LR0 LR1 NDB1) as LKA.
                assert (BKF2 : GzCallP.gz_bkeep d d2 LBL (fun a => gzfp (Lof d LBL) p g a)).
                { pose proof (GzReadTopK.rd_bkeep_trans d d1 d2 LBL LBL1 _ _ BKc LK BKE LR0 ND0d NDB0) as BK2.
                  apply (GzReadTopE.rd_bkeep_mono d d2 LBL _ _ BK2). intros k Hk Hall a Ha.
                  assert (HXc : Xk a \/ gzfp (Lof dR LBLR) p gR a).
                  { destruct (Hall a Ha) as [Hx|Hx]; [exact Hx|].
                    destruct (HWIN a Hx) as [Hx'|(_ & Nb)]; [exact Hx'|].
                    exfalso. apply Nb. exists k. split; [exact Hk| exact Ha]. }
                  destruct HXc as [Hx|Hx]; [exact (XKS a Hx)| exact (FPR a Hx)]. }
                 
                pose proof HP2 as (_ & HWQ1 & HUI1 & HCOPY1).
                assert (QF2 : GzStateP.gz_in_heap (Lof d2 LBL2) g2 LBL2
                              /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                   (fun _ : Z * list Z * gzst => g2) p (-1, bytes, g2) m2 (Lof d2 LBL2)
                              /\ GzReadP.buf_bytes PS b bytes m2
                              /\ GzReadPW2.blk_mkeep g g2 (Lof d LBL) (Lof d2 LBL2)
                              /\ exists junk, rw_cells PS m2 b [CB (Z.to_nat len) junk]).
                { split; [exact HIH2|].
                  split.
                  { split; [split; [exact Hrep2|] |].
                    - rewrite Eg2. apply GzReadFacts.rhinv_error_m; [exact HRH1| right; right; left; reflexivity].
                    - rewrite Eg2. unfold gz_error_m. destruct alloc2;
                        (split; [exact HWQ1| split; [exact HUI1| exact HCOPY1]]). }
                  split.
                  { destruct bytes as [|bt bytes]; [| discriminate EL].
                    exact (rd_CB0 m2 b ltac:(rewrite <- Hb; pose proof (bv_unsigned_in_range 64 w1) as R;
                                              change (bv_modulus 64) with (2^64) in R; lia)). }
                  split.
                  {  
                    intros b0 Ib Ib2.
                    destruct HIH2 as (_ & HIN2 & _). destruct (HIN2 b0 Ib2) as (k2 & Ek2 & Ik2).
                    destruct HIH0 as (_ & HIN0 & _). destruct (HIN0 b0 Ib) as (k & Ek & _).
                    pose proof CPE as [DPE2 _]. destruct DPE2 as (_ & _ & _ & RH2 & LR2 & _).
                    destruct (GzReadTopK.rd_lookup_of_bmap _ _ b0 k2 LR2 Ek2) as (e2 & Lx2 & Fx2).
                    assert (Blt : Z.of_N b0 < DState.d_alloc_n d).
                    { pose proof (GzZrC9h.bmap_key9 _ _ _ _ Ek) as Ib0. pose proof LT0 as LT0'.
                      rewrite Forall_forall in LT0'. apply in_map_iff in Ib0. destruct Ib0 as ([y v] & Ey & Iy).
                      cbn in Ey. subst y. exact (LT0' _ Iy). }
                    pose proof (OKP2 b0 e2 ltac:(clear - Blt EAL1; lia) Lx2) as Lx1.
                    pose proof (OKP b0 e2 ltac:(clear - Blt AMR; lia) Lx1) as LxR.
                    pose proof (HOK0 b0 e2 Blt LxR) as Lx0.
                    destruct (GzReadTopK.rd_lookup_of_bmap _ _ b0 k LR0 Ek) as (e & Lx & Fx).
                    rewrite Lx0 in Lx. injection Lx as <-.
                    pose proof (LKA b0 e2 k Lx0 Lx2 Ek) as Hk2.
                    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH2) as NDA2. rewrite map_app in NDA2.
                    assert (Ekk : k = k2).
                    { apply (GzReadTopK.rd_nodup_map_inj blk_id LBL2 k k2 (NoDup_app_remove_l _ _ NDA2) Hk2 Ik2).
                      congruence. }
                    subst k2. rewrite Ek2, Ek. reflexivity. }
                  {  
                    destruct (GzFlA.gzrep_fieldsP m1 (Lof d1 LBL1) p g1 Hrep1)
                      as (_ & _ & _ & _ & _ & _ & _ & HS1' & _ & Hap1).
                    assert (TB : DState.d_alloc_n dR + Z.of_nat (GzRunS.gz_ntick es) < 2^32)
                      by (clear - BudR Ent; unfold GzReadPW2.GZREAD_TICKS_W in BudR; lia).
                    destruct WC2 as (junk & RC).
                    exists junk. apply (GzReadFrameP.grf_rw_cells_agree PS m1 m2 _ _ RC).
                    intros a Ha. cbn [cells_size csize] in Ha.
                    rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia).
                    assert (Hib : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha; lia).
                    destruct (proj2 HBPR a Hib) as (N1 & N2).
                    pose proof (HWCR a Hib) as HC0.
                    pose proof (proj2 (HW a Hib)) as HaB.
                    pose proof (GzReadTopE.rd_buf_client dR d1 LB LBLR LBL1 es p gR g1 (bv_unsigned sp - 48) a LRR NDR LR1
                                  NDB1 LTR AN0R TB Eids1 EVO OKP LK2 SE1 HIH1 N1 HC0) as HC1.
                    pose proof (GzReadTopE.rd_buf_not_errx st1 dR d1 LB LBLR LBL1 m1 es p gR g1 (bv_unsigned sp - 48) a
                                  LRR NDR LR1 LTR AN0R TB Eids1 EVO OKP LK2 SE1 HIH1 RH1 ATS MK2 NEW Hap1 HS1' N1
                                  HC0) as NX.
                    assert (Ha64 : 0 <= a < 2^64) by (clear - Hib Hb0 HaB HB47; unfold GzReadP.in_buf in Hib; lia).
                    exact (proj1 (GzCallConcP.gzc_rpres_client (LB ++ LBL1) (bv_unsigned sp - 48)
                                    (fun a => GzOpenS.gz_error_x (Lof d1 LBL1) p g1 a
                                              \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
                                    m1 m2 a RPE Ha64 HC1 ltac:(intros [Hw|Hx]; [exact (NX Hw) | exact (N2 Hx)]))). } }
                eapply evt_mono.
                { apply (GzReadTopC.rd_exit Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5
                           s6 s7 s8 s9 s10 s11 j m0 _ (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a)
                           (-1) m2 st2 d2 LBL2 fc2 (Z_to_bv 64 (AddrPS.f_gzread + 208)) t0' t1' t2' (Z_to_bv 64 p) a0'
                           a1''' a2''' a3' a4' a5' a6' a7' S2 S3 t3' t4' t5' t6' F2
                           (fun m' LBL' => GzStateP.gz_in_heap (Lof d2 LBL') g2 LBL'
                                         /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                              (fun _ : Z * list Z * gzst => g2) p (-1, bytes, g2) m' (Lof d2 LBL')
                                         /\ GzReadP.buf_bytes PS b bytes m'
                                         /\ GzReadPW2.blk_mkeep g g2 (Lof d LBL) (Lof d2 LBL')
                                         /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk])
                           PRE HDx MU WM CPc FR2 HXF2 LKA ltac:(lia) QF2). }
                intros ms' (t0'' & t1'' & t2'' & a1'''' & a2'''' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                            & t6'' & F'' & fc'' & m' & LBL' & E & CPf & LKf & HQf).
                exists t0'', t1'', t2'', a1'''', a2'''', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F'', fc'', m',
                  LBL'.
                split; [exact E|]. split; [exact CPf|]. split; [exact LKf|]. split; [exact (proj1 HQf)|].
                split; [exact BKF2| exact (proj2 HQf)].
          --  
             apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 _ _)). apply implM_ret.
             rewrite rd_ret. unfold GzReadP.wz. rewrite EZ.
             apply Bool.negb_false_iff in EA. apply Z.eqb_eq in EA.
             assert (HE01 : gz_err g1 = 0 \/ gz_err g1 = -5).
             { unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in ES.
               destruct (Z.eqb_spec (gz_err g1) 0) as [E0|N0]; [left; exact E0|].
               destruct (Z.eqb_spec (gz_err g1) (-5)) as [E5|N5]; [right; exact E5|]. cbn in ES. discriminate. }
             apply (GzReadTopW1.rdt_back_zero_ok (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48))
                      gp tp u0 u1 u2 (Z_to_bv 64 (-1)) ua1 ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                      u3 u4 u5 u6 F' fc' m1 p g1 pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                      Hp HPH HE01 EA Hc1 L1 L2 L3 L4).
             intros a0' a1'.
             eapply evt_mono.
             { apply (GzReadTopC.rd_exit Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5
                        s6 s7 s8 s9 s10 s11 j m0 _ (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a)
                        0 m1 st1 d1 LBL1 fc' (Z_to_bv 64 (AddrPS.f_gzread + 136)) u0 u1 u2
                        (Z_to_bv 64 p) a0' a1' ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 u3 u4 u5 u6 F'
                        (fun m' LBL' => GzStateP.gz_in_heap (Lof d1 LBL') g1 LBL' /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                          (fun _ : Z * list Z * gzst => g1) p (0, bytes, g1) m' (Lof d1 LBL')
                                        /\ GzReadP.buf_bytes PS b bytes m'
                                        /\ GzReadPW2.blk_mkeep g g1 (Lof d LBL) (Lof d1 LBL')
                                        /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk])
                        PRE HDx MU WM CP FR1 HXF LK ltac:(lia)
                        (conj HIH1 (conj HP2 (conj BB2 (conj MK WC2))))). }
             intros ms' (t0' & t1' & t2' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F''
                         & fc'' & m' & LBL' & E & CPf & LKf & HQf).
             exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'', fc'', m', LBL'.
             split; [exact E|]. split; [exact CPf|]. split; [exact LKf|]. split; [exact (proj1 HQf)|].
          split; [exact BKF| exact (proj2 HQf)].
      +  
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 _ _)). apply implM_ret.
        rewrite rd_ret. unfold GzReadP.wz.
        apply Nat.eqb_neq in EL.
        assert (HN : 0 < Z.of_nat (length bytes) < 2^31) by (unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia).
        apply (GzReadTopW1.rdt_back_pos (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp
                 u0 u1 u2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p) ua1 ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                 u3 u4 u5 u6 F' fc' m1 (Z.of_nat (length bytes)) _ HN).
        intros a0'.
        eapply evt_mono.
        { apply (GzReadTopC.rd_exit Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 j m0 _ (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a)
                   (Z.of_nat (length bytes)) m1 st1 d1 LBL1 fc' (Z_to_bv 64 (AddrPS.f_gzread + 136)) u0 u1 u2
                   (Z_to_bv 64 p) a0' ua1 ua2 ua3 ua4 ua5 ua6 ua7 S2 S3 u3 u4 u5 u6 F'
                   (fun m' LBL' => GzStateP.gz_in_heap (Lof d1 LBL') g1 LBL' /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                     (fun _ : Z * list Z * gzst => g1) p (Z.of_nat (length bytes), bytes, g1) m'
                                     (Lof d1 LBL')
                                   /\ GzReadP.buf_bytes PS b bytes m'
                                   /\ GzReadPW2.blk_mkeep g g1 (Lof d LBL) (Lof d1 LBL')
                                   /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk])
                   PRE HDx MU WM CP FR1 HXF LK ltac:(lia)
                   (conj HIH1 (conj HP2 (conj BB2 (conj MK WC2))))). }
        intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'' & fc'' & m'
                    & LBL' & E & CPf & LKf & HQf).
        exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'', fc'', m', LBL'.
        split; [exact E|]. split; [exact CPf|]. split; [exact LKf|]. split; [exact (proj1 HQf)|].
          split; [exact BKF| exact (proj2 HQf)].
  Qed.

   
  Definition rd_body : Z -> gzst -> Prop.
  Proof.
    let t := eval red in (@GzReadPW2.gzread_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
          GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
          GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
          GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzread Dx) in
    lazymatch t with forall p g, @?F p g => exact F end.
  Defined.

   
  Lemma rd_at_a1 : forall p g, gz_again g <> 0 -> rd_body p g.
  Proof.
    intros p g A1x w1 w2 b len Hb Hlen Hsx Hrange f sf Hf Hsf.
    unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HA PRE Hrep HIH Hh Hd Hx HW HWC.
    destruct HA as (Ha0 & Ea1 & Ea2). subst a1 a2.
    change (GzZrC0.ZCPRE Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B) in PRE.
    destruct Hh as (HRH & HWQ & HUI & HMO & HWB & HCOPY & HEA & HBND & HSZ).
    pose proof HRH as (HMd & _).
    destruct Hx as (HBP & HLOC & Hb0 & HPRL).
    destruct (GzZrC1b.zcpre_mem Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP].
    destruct DP as (RH & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST) as LO0.
    pose proof Hrep as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (rd_ranges g Hr) as (HMr & HEr & HAr).
    destruct (rd_rhinv_facts g HRH) as (HA01 & HHr).
    pose proof HS as (kS & EkS & AkS & SkS).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS RH
                ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS))) as (KS0 & KS1 & KS2).
    assert (Hp : 0 < p) by (pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m kS RH
                              ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS))); lia).
    assert (HPH : p + 248 <= 2^47) by lia.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    assert (Ew2 : w2 = Z_to_bv 64 len)
      by (apply rd_len_word; [exact Hsx | exact Hlen | unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia]).
    subst w2.
    pose proof PRE as [_ XP2]. destruct XP2 as (_ & _ & HRA & _ & _ & _ & _ & _ & Han & Hbud & _).
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (ATS : ATOP <= bv_unsigned sp - 48) by lia.
    assert (LOS : lo <= bv_unsigned sp - 48) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (apply unsigned_lit; lia).
    assert (HB0 : 0 <= b < 2^64) by (subst b; apply bv_unsigned_in_range).
    unfold GzReadP.wz.
     
    assert (BUFOUT : forall a, GzReadP.in_buf b len a -> a < bv_unsigned sp - 48 \/ bv_unsigned sp <= a)
      by (intros a Ha; destruct (HW a Ha) as [[H1|H1] _]; lia).
    assert (FPOUT : forall a, gzfp (Lof d LBL) p g a -> 0 <= a < bv_unsigned sp - 48)
      by (intros a Ha; destruct (rd_fp_below st LB LBL m d p g a RH Hrep Ha); lia).
     
    assert (PUSH : forall (m0 : mem), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> wmono PS m m0 ->
              gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m0 (Lof d LBL) p g
              /\ (exists junk, rw_cells PS m0 b [CB (Z.to_nat len) junk])).
    { intros m0 MU WM. split.
      - apply (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m0 (Lof d LBL) (Lof d LBL) p g
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl)).
        intros a Ha. pose proof (FPOUT a Ha) as Ha'.
        apply MU. assert (WV : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
        rewrite WV. cbn [outside]. split; [lia| exact I].
      - destruct HBP as ((junk & RC) & _). exists junk.
        apply (GzStateP.rw_cells_agree PS m m0 _ _ RC WM).
        intros a Ha. cbn [cells_size csize] in Ha.
        rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia).
        assert (Hib : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha; lia).
        pose proof (proj2 (HW a Hib)) as HaB.
        assert (WV : bv_unsigned (wa a) = a)
          by (unfold wa; apply unsigned_lit; clear - Hib Hb0 HaB HB47; unfold GzReadP.in_buf in Hib; lia).
        apply MU. rewrite WV. cbn [outside].
        destruct (BUFOUT a Hib) as [H1|H1]; (split; [clear - H1; lia| exact I]). }
     
    assert (EM : (gz_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact HMd).
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) eqn:RF.
    -  
      exfalso. apply andb_prop in RF. destruct RF as [RF _]. apply andb_prop in RF. destruct RF as [_ Eg].
      apply Z.eqb_eq in Eg. exact (A1x Eg).
    -  
      pose proof PRE as [_ XP3]. destruct XP3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS0).
      destruct IDS0 as (LT0 & _).
      assert (OLD : forall b0, In b0 (gz_blks g) -> Z.of_N b0 < DState.d_alloc_n d).
      { intros b0 Ib0. pose proof HIH as (_ & HIN & _). destruct (HIN b0 Ib0) as (k & Ek & _).
        pose proof (GzZrC9h.bmap_key9 _ _ _ _ Ek) as IM. apply in_map_iff in IM. destruct IM as ([x e] & Ex & Ix).
        cbn in Ex. subst x. rewrite Forall_forall in LT0. exact (LT0 _ Ix). }
      assert (W2 : forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned sp - 48) a)
        by (intros a Ha; exact (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp)
                                  (bv_unsigned sp - 48) a (HWC a Ha) ltac:(lia) (fun H => H))).
      destruct HA01 as [A0|A1].
      + exfalso. exact (A1x A0).
      +  
        assert (HRH0 : GzReadM.gz_rhinv (GzFlA.gz_err0 g))
          by exact (GzReadFacts.rhinv_error_m g ZIface.Z_OK None None HRH ltac:(left; reflexivity)).
        assert (HMO0 : GzReadRun.gz_msgok (GzFlA.gz_err0 g)) by (intros _; reflexivity).
        pose (F1 := Nat.max f sf).
        assert (HF1 : (GzReadM.GZ_RD_FUEL <= F1)%nat) by exact (Nat.le_trans _ _ _ Hf (Nat.le_max_l f sf)).
        assert (HSF0 : (GzRdSFuel.GZ_RD_SFUEL (GzFlA.gz_err0 g) <= sf)%nat) by (rewrite rd_sfuel_err0; exact Hsf).
        assert (HF2 : (GzRdSFuel.GZ_RD_SFUEL (GzFlA.gz_err0 g) <= F1)%nat)
          by exact (Nat.le_trans _ _ _ HSF0 (Nat.le_max_r f sf)).
        apply (GzErrNullP.zliftS_run_eq _
                 (fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g)
                              (fun _ => ZIface.sbind (RM F1 F1 len hk (GzFlA.gz_err0 g)) (KR hk))) d st _ _).
        { exact (eq_trans (gzread_m_go1 f sf len g (ZHooksS.gs0 d) HMd RF A1
                             ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia))
                   (rd_go1_fuel f sf F1 len g (ZHooksS.gs0 d) HRH0 HMO0 (conj HWB (conj HWQ HUI)) HCOPY
                      (proj1 (proj2 Hd)) (proj1 Hd) Hrange Hf HSF0 HF2)). }
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (rdt_frame_w ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo _ ST LOS MI).
        intros m0 junk MU WM MI0 ST0 FR.
        destruct (PUSH m0 MU WM) as (Hrep0 & BC0).
        pose proof Hrep0 as (pa' & ma' & ia' & oa' & nx' & sx' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1'
                             & pad2' & zr1' & zr2' & _ & Hc' & L1' & L2' & L3' & L4' & _).
        apply (GzReadTopW1.rdt_pass1 ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 w1 (Z_to_bv 64 len)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 p g pa' ma' ia' oa' nx' sx' jk'
                 hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2' _ Hp HPH HEr HMd A1 Hc' L1' L2' L3' L4').
        intros a3' a4'.
        apply evt_done.
        assert (PRE1 : GzZrC0.ZCPRE (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B)
          by exact (GzZrC9a.zpre_push Dx GzReadPW2.GZREADX_TICKS_W (Dx - 48) 0 m m0 st d LB LBL ra ra sp tp fc lo B PRE
                      ltac:(lia) ltac:(lia) ltac:(unfold GzReadPW2.GZREADX_TICKS_W; lia)
                      ltac:(unfold GzReadPW2.GZREADX_TICKS_W in Hbud; lia) HRA MU WM MI0 ST0).
        assert (PREE : GzZrC0.ZCPRE DE GzOpenS.GZERROR_TICKS m0 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzread + 112))
                         (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B)
          by exact (GzZrC9a.zpre_push Dx GzReadPW2.GZREADX_TICKS_W DE GzOpenS.GZERROR_TICKS m m0 st d LB LBL ra
                      (Z_to_bv 64 (AddrPS.f_gzread + 112)) sp tp fc lo B PRE
                      ltac:(unfold RFREE_STACKP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK in HDE; lia)
                      HDEx ltac:(unfold GzReadPW2.GZREADX_TICKS_W; lia)
                      ltac:(unfold GzReadPW2.GZREADX_TICKS_W, GzOpenS.GZERROR_TICKS in *; lia)
                      ltac:(vm_compute; reflexivity) MU WM MI0 ST0).
        pose proof PRE1 as [DP1 _]. destruct DP1 as (RH0 & LR0 & _).
        pose proof PRE as [_ XP4]. destruct XP4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS4).
        destruct IDS4 as (_ & ND0).
        destruct (GzFlA.gzrep_fieldsP m0 (Lof d LBL) p g Hrep0) as (pa2 & ma2 & ia2 & oa2 & C120 & C128 & RS & HS0 & _ & Hap).
        pose proof RS as (_ & _ & MSG & _).
        assert (HKS : exists kS : block, In kS LBL /\ blk_addr kS = p /\ 248 <= blk_size kS).
        { exists kS. split; [exact (LibBlkMap.bmap_In _ _ _ _ EkS)| split; [exact AkS| lia]]. }
        assert (HAPART : forall (b0 : N) (s : list Z) (k : block), gz_msg g = GzMsg b0 s -> Lof d LBL b0 = Some k ->
                  blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k).
        { intros b0 s k EMs Lk. exact (Hap b0 k (in_owned_msg g b0 s EMs) Lk). }
        assert (IDS : GzCloseCalleeS.ids_listed GzCallConcP.gzc_bmap d LBL (GzCloseCalleeS.msg_frees g)).
        { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
          destruct (gz_msg g) as [|bm sm] eqn:EMSG; [split; [constructor| intros b0 []]|].
          destruct (gz_err g =? Z_MEM_ERROR); [split; [constructor| intros b0 []]|].
          split; [constructor; [intros Hn; inversion Hn| constructor]|].
          intros b0 [<-|[]].
          assert (Hbm : In bm (gz_blks g))
            by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g bm sm EMSG)).
          pose proof HIH as (_ & HIN & _).
          destruct (HIN bm Hbm) as (km & Ekm & _).
          split; [| exists km; split; [exact Ekm| exact (LibBlkMap.bmap_In _ _ _ _ Ekm)]].
          rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LR0 Ekm). discriminate. }
        assert (K2_lfr : GzRunFacts.gz_lfr ZHooksD.G0
                           (fun hk => ZIface.sbind (RM F1 F1 len hk (GzFlA.gz_err0 g)) (KR hk))).
        { apply GzRunFacts.gz_lfr_bind;
            [exact (GzReadLfrS.gz_read_m_lfr_rd StrError.strerror_m F1 ZHooksD.G0 F1 F1 F1 len (GzFlA.gz_err0 g))|].
          intros r. exact (KR_lfr r). }
        assert (K2_run : forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
                  exists b2 gh2, ZIface.sbind (RM F1 F1 len (ZHooksS.hooksS ZHooksD.G0) (GzFlA.gz_err0 g))
                                   (KR (ZHooksS.hooksS ZHooksD.G0)) gh = Prog.MRet (b2, gh2)
                    /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh).
        { intros gh SW.
          destruct (HRUN (GzFlA.gz_err0 g) F1 len ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia) (conj HRH0 HMO0)
                      (conj HWB (conj HWQ HUI)) gh SW)
            as (r1 & gh1 & es1 & E1 & _ & Es1 & Ec1 & _ & _ & _ & _ & _ & SW1 & R1).
          destruct R1 as ((HRE1 & PE1 & _) & _).
          destruct (KR_run r1 _ gh1 (proj2 HRE1) PE1 (GzReadM.gz_rhinv_path (snd r1) (proj1 HRE1)) SW1)
            as (b2 & gh2 & E2 & Es2 & Ec2).
          exists b2, gh2. unfold ZIface.sbind, RM. rewrite E1. split; [exact E2| split; congruence]. }
        refine (GzFlC8.callee_seq (fun hk => GzErrorS.gz_msg_free_h hk g)
                  (fun _ hk => ZIface.sbind (RM F1 F1 len hk (GzFlA.gz_err0 g)) (KR hk))
                  (fun _ => 0) 0 (gz_blks g) (fun _ _ => True) d st _ _ _
                  (GzFlC10.msg_free_runLd g (gz_blks g) HMO (Permutation_refl _))
                  (fun _ => K2_lfr) (fun _ _ gh _ SW => K2_run gh SW) (proj1 (proj2 Hd))
                  (GzErrNullP.gz_error_null_spec_zSP DE HDE (Z_to_bv 64 (AddrPS.f_gzread + 112))
                     (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 p)
                     (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 w1 (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc m0 st d LB LBL p ma2 g lo B
                     ltac:(apply unsigned_lit; clear - Hp HPH; lia) Hp ltac:(apply unsigned_lit; clear - Hp HPH; lia)
                     ltac:(apply unsigned_lit; clear - Hp HPH; lia)
                     C120 HEr C128 MSG HKS HAPART IDS PREE) _).
        intros [] es d2 st2 ms2 _ EVO Ent Ean Esc Ecf SW2 HQ1.
        unfold GzCloseCalleeS.callee_post in HQ1. cbv beta iota in HQ1.
        destruct HQ1 as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc'
                         & m2 & LBL2 & Ems & CP2 & FP2 & C120' & C128').
        subst ms2.
        destruct (rd_err0 st st2 d d2 LB LBL LBL2 m0 m2 p g (Z_to_bv 64 (bv_unsigned sp - 48)) tp lo B fc'
                    RH0 LR0 ND0 Etp Hrep0 HIH CP2 FP2 C120' C128')
          as (Hrep2 & HIH2 & LK2 & FPS & MK2 & WX & Edt & Eal & Esc2 & Ecf2 & INB).
        pose proof CP2 as [DP2 _]. destruct DP2 as (_ & _ & _ & _ & _ & RP2 & _).
        rewrite Espk in RP2.
        assert (FR2 : rw_cells PS m2 (bv_unsigned sp - 48) (GzZrW2.zfr junk s3 s2 s1 s0 ra)).
        { apply (rd_frame_kept sp tp (LB ++ LBL) (GzOpenS.gz_error_x (Lof d LBL) p g) m0 m2 junk s3 s2 s1 s0 ra
                   ATS Etp RP2); [| exact FR].
          intros a Ha. left. pose proof (FPOUT a (WX a Ha)) as Hfa. clear - Hfa. lia. }
        assert (WIN : forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha. destruct (WX a Ha) as [Hpa|(b0 & k & _ & _ & Lk & Hka)].
          - exists kS. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS)| clear - Hpa AkS SkS; lia].
          - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hka]. }
        assert (PRER2 : GzZrC0.ZCPRE Dr GzReadPW2.GZREAD_TICKS_W m2 st2 d2 LB LBL2 (Z_to_bv 64 (AddrPS.f_gzread + 136))
                          (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc' lo B)
          by exact (GzZrC9a.zpre_next (Dx - 48) 0 Dr GzReadPW2.GZREAD_TICKS_W m0 st d LB LBL ra
                      (Z_to_bv 64 (AddrPS.f_gzread + 136)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
                      (GzOpenS.gz_error_x (Lof d LBL) p g) st2 d2 m2 LBL2 fc' PRE1 CP2 WIN ltac:(clear - HDr; lia)
                      rd_ra_even Esc2 Ecf2 ltac:(clear - Eal; lia)
                      ltac:(clear - Hbud Eal; unfold GzReadPW2.GZREADX_TICKS_W, GzReadPW2.GZREAD_TICKS_W in *; lia)).
        assert (BP2 : GzReadP.buf_pre PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp p (GzFlA.gz_err0 g) b len m2
                        (Lof d2 LBL2) tp).
        { split.
          - destruct BC0 as (jb & RC). exists jb.
            apply (GzReadFrameP.grf_rw_cells_agree PS m0 m2 _ _ RC).
            intros a Ha. cbn [cells_size csize] in Ha.
            rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia).
            assert (Hib : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha; lia).
            pose proof (proj2 (HW a Hib)) as HaB.
            destruct (proj2 HBP a Hib) as (N1 & N2).
            assert (Ha64 : 0 <= a < 2^64) by (clear - Hib Hb0 HaB HB47; unfold GzReadP.in_buf in Hib; lia).
            exact (proj1 (GzCallConcP.gzc_rpres_client (LB ++ LBL) (bv_unsigned sp - 48)
                            (fun a => GzOpenS.gz_error_x (Lof d LBL) p g a
                                      \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
                            m0 m2 a RP2 Ha64 (W2 a Hib)
                            ltac:(intros [Hw|Hx]; [exact (N1 (WX a Hw)) | exact (N2 Hx)]))).
          - intros a Ha. destruct (proj2 HBP a Ha) as (N1 & N2). split; [intros Hf'; exact (N1 (FPS a Hf'))| exact N2]. }
        assert (W2R : forall a, GzReadP.in_buf b len a ->
                  GzCallConcP.gzc_rclient (LB ++ LBL2) (bv_unsigned sp - 48) a)
          by (intros a Ha; exact (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ LBL2) (bv_unsigned sp - 48)
                                    (bv_unsigned sp - 48) a (W2 a Ha) (Z.le_refl _)
                                    (fun HI => INB a HI (proj1 (proj2 HBP a Ha))))).
        assert (Hd2 : GzReadPW2.rd_f2s (GzFlA.gz_err0 g) d2)
          by (unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *; rewrite Edt; exact Hd).
        rewrite rd_ret112.
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (GzReadTopW1.rdt_back_err (Z_to_bv 64 (AddrPS.f_gzread + 112)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp
                 u0 u1 u2 (Z_to_bv 64 (-1)) ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 w1
                 F' fc' m2 p len _ ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia)).
        apply evt_done.
        abstract (exact (step_read m st d LB LBL ra sp gp tp fc lo B p g w1 b len F1 F1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 junk m0 m2 st2 d2 LBL2 fc' (GzFlA.gz_err0 g) (GzOpenS.gz_error_x (Lof d LBL) p g)
                 u0 u1 u2 ua3 ua4 ua5 ua6 ua7 w1 (Z_to_bv 64 len) u3 u4 u5 u6 F'
                 PRE MU WM Hb Hrange HF1 HF2 Hp HPH HW W2R CP2 WX LK2 ltac:(clear - Eal; lia) FR2 FPS MK2
                 ltac:(intros b0 Ib0; rewrite Eal; exact (OLD b0 Ib0)) PRER2 Hrep2 HIH2
                 HRH0 HWQ HUI HMO0 HWB HCOPY HEA HBND
                 (fun Hs => False_ind _ ltac:(destruct (HSZ Hs) as [_ Hag]; clear - Hag A1; lia)) Hd2 BP2 HLOC Hb0 HPRL
                 PRE1 ltac:(rewrite Eal; apply Z.le_refl) Esc2 Ecf2 (fun a Ha => rd_fp_in_blks LB LBL m d p g a Hrep Ha)
                 (GzReadTopE.rd_bkeep_freed d d2 LBL LBL2 p g FP2 LR0
                    ltac:(pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m0 RH0) as NDA;
                          rewrite map_app in NDA; exact (NoDup_app_remove_l _ _ NDA)))
                 HIH
                 ltac:(intros x e _ Hx; destruct FP2 as (_ & LKF & _ & _); rewrite LKF in Hx;
                       destruct (existsb (N.eqb x) (GzCloseCalleeS.msg_frees g)); [discriminate Hx| exact Hx]))).
  Qed.

  Theorem gzread_at : @GzReadPW2.gzread_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzread Dx.
  Proof.
    intros p g.
    destruct (Z.eq_dec (gz_again g) 0) as [A0x|A1x]; [| exact (rd_at_a1 p g A1x)].
    intros w1 w2 b len Hb Hlen Hsx Hrange f sf Hf Hsf.
    unfold GzReadPW2.rd_contractBKD, GzReadPW2.rdo_contractBKD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B HA PRE Hrep HIH Hh Hd Hx HW HWC.
    destruct HA as (Ha0 & Ea1 & Ea2). subst a1 a2.
    change (GzZrC0.ZCPRE Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B) in PRE.
    destruct Hh as (HRH & HWQ & HUI & HMO & HWB & HCOPY & HEA & HBND & HSZ).
    pose proof HRH as (HMd & _).
    destruct Hx as (HBP & HLOC & Hb0 & HPRL).
    destruct (GzZrC1b.zcpre_mem Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP].
    destruct DP as (RH & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST) as LO0.
    pose proof Hrep as (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (rd_ranges g Hr) as (HMr & HEr & HAr).
    destruct (rd_rhinv_facts g HRH) as (HA01 & HHr).
    pose proof HS as (kS & EkS & AkS & SkS).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS RH
                ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS))) as (KS0 & KS1 & KS2).
    assert (Hp : 0 < p) by (pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m kS RH
                              ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ EkS))); lia).
    assert (HPH : p + 248 <= 2^47) by lia.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    assert (Ew2 : w2 = Z_to_bv 64 len)
      by (apply rd_len_word; [exact Hsx | exact Hlen | unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia]).
    subst w2.
    pose proof PRE as [_ XP2]. destruct XP2 as (_ & _ & HRA & _ & _ & _ & _ & _ & Han & Hbud & _).
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (ATS : ATOP <= bv_unsigned sp - 48) by lia.
    assert (LOS : lo <= bv_unsigned sp - 48) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (apply unsigned_lit; lia).
    assert (HB0 : 0 <= b < 2^64) by (subst b; apply bv_unsigned_in_range).
    unfold GzReadP.wz.
     
    assert (BUFOUT : forall a, GzReadP.in_buf b len a -> a < bv_unsigned sp - 48 \/ bv_unsigned sp <= a)
      by (intros a Ha; destruct (HW a Ha) as [[H1|H1] _]; lia).
    assert (FPOUT : forall a, gzfp (Lof d LBL) p g a -> 0 <= a < bv_unsigned sp - 48)
      by (intros a Ha; destruct (rd_fp_below st LB LBL m d p g a RH Hrep Ha); lia).
     
    assert (PUSH : forall (m0 : mem), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m0 -> wmono PS m m0 ->
              gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m0 (Lof d LBL) p g
              /\ (exists junk, rw_cells PS m0 b [CB (Z.to_nat len) junk])).
    { intros m0 MU WM. split.
      - apply (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m0 (Lof d LBL) (Lof d LBL) p g
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl)).
        intros a Ha. pose proof (FPOUT a Ha) as Ha'.
        apply MU. assert (WV : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
        rewrite WV. cbn [outside]. split; [lia| exact I].
      - destruct HBP as ((junk & RC) & _). exists junk.
        apply (GzStateP.rw_cells_agree PS m m0 _ _ RC WM).
        intros a Ha. cbn [cells_size csize] in Ha.
        rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia).
        assert (Hib : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha; lia).
        pose proof (proj2 (HW a Hib)) as HaB.
        assert (WV : bv_unsigned (wa a) = a)
          by (unfold wa; apply unsigned_lit; clear - Hib Hb0 HaB HB47; unfold GzReadP.in_buf in Hib; lia).
        apply MU. rewrite WV. cbn [outside].
        destruct (BUFOUT a Hib) as [H1|H1]; (split; [clear - H1; lia| exact I]). }
     
    assert (EM : (gz_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact HMd).
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) eqn:RF.
    -  
      apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (-1, @nil Z, g)) d st _ _).
      { cbv beta. unfold GzReadM.gzread_m. rewrite EM, RF. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
      cbv beta iota.
      apply andb_prop in RF. destruct RF as [RF Eh]. apply andb_prop in RF. destruct RF as [Es Eg].
      apply Z.eqb_eq in Eg. apply Z.eqb_eq in Eh. destruct (rd_serious_ne g Es) as (N0 & N5).
      apply (rdt_frame_w ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo _ ST LOS MI).
      intros m0 junk MU WM MI0 ST0 FR.
      destruct (PUSH m0 MU WM) as (Hrep0 & BC0).
      pose proof Hrep0 as (pa' & ma' & ia' & oa' & nx' & sx' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2'
                           & zr1' & zr2' & _ & Hc' & L1' & L2' & L3' & L4' & _).
      apply (GzReadTopW1.rdt_refuse ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 w1 (Z_to_bv 64 len) a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 p g pa' ma' ia' oa' nx' sx' jk' hw' ef' rs' fn'
               ni' no' ao' pad1' pad2' zr1' zr2' _ Hp HPH HMr HEr HAr ltac:(lia)
               (or_intror (conj HMd (conj N0 (conj N5 (conj Eg Eh))))) Hc' L1' L2' L3' L4').
      intros a3' a4'.
      assert (PRE1 : GzZrC0.ZCPRE (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B)
        by exact (GzZrC9a.zpre_push Dx GzReadPW2.GZREADX_TICKS_W (Dx - 48) 0 m m0 st d LB LBL ra ra sp tp fc lo B PRE
                    ltac:(lia) ltac:(lia) ltac:(unfold GzReadPW2.GZREADX_TICKS_W; lia)
                    ltac:(unfold GzReadPW2.GZREADX_TICKS_W in Hbud; lia) HRA MU WM MI0 ST0).
      eapply evt_mono.
      { apply (GzReadTopC.rd_exit Dx GzReadPW2.GZREADX_TICKS_W m st d LB LBL ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 junk m0 (fun _ => False) (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) (-1)
                 m0 st d LBL fc ra t0 t1 t2 s1 (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3' a4' a5 a6 a7 s2 s3 t3 t4 t5 t6 F
                 (fun m' LBL' => GzStateP.gz_in_heap (Lof d LBL') g LBL' /\ GzReadPW2.rd_hpostW2 PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                   (fun _ : Z * list Z * gzst => g) p (-1, [], g) m' (Lof d LBL')
                                 /\ GzReadP.buf_bytes PS b [] m'
                                 /\ GzReadPW2.blk_mkeep g g (Lof d LBL) (Lof d LBL')
                                 /\ exists junk, rw_cells PS m' b [CB (Z.to_nat len) junk])
                 PRE HDx MU WM
                 (GzZrC1b.cpost_refl (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
                    (fun _ => False) PRE1 ltac:(lia))
                 FR (fun a Ha => False_ind _ Ha)
                 ltac:(intros x e k _ _ Ekx; exact (LibBlkMap.bmap_In _ _ _ _ Ekx))
                 ltac:(lia)
                 ltac:(split; [exact (GzReadTopE.rd_in_heap_drop _ LB LBL g HIH)|]; split; [split; [split; [exact Hrep0 | exact HRH] | split; [exact HWQ | split; [exact HUI | exact HCOPY]]]
                             | split; [exact (rd_CB0 m0 b ltac:(lia)) | split; [intros b0 _ _; reflexivity | exact BC0]]])). }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3'' & a4'' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                  & LBL' & E & CP & LK & HQ).
      exists t0', t1', t2', a1', a2', a3'', a4'', a5', a6', a7', t3', t4', t5', t6', F', fc', m', LBL'.
      split; [exact E|]. split; [exact CP|]. split; [exact LK|]. split; [exact (proj1 HQ)|].
      split; [exact (GzReadTopE.rd_bkeep_refl d LBL _)| exact (proj2 HQ)].
    -  
      pose proof PRE as [_ XP3]. destruct XP3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS0).
      destruct IDS0 as (LT0 & _).
      assert (OLD : forall b0, In b0 (gz_blks g) -> Z.of_N b0 < DState.d_alloc_n d).
      { intros b0 Ib0. pose proof HIH as (_ & HIN & _). destruct (HIN b0 Ib0) as (k & Ek & _).
        pose proof (GzZrC9h.bmap_key9 _ _ _ _ Ek) as IM. apply in_map_iff in IM. destruct IM as ([x e] & Ex & Ix).
        cbn in Ex. subst x. rewrite Forall_forall in LT0. exact (LT0 _ Ix). }
      assert (W2 : forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned sp - 48) a)
        by (intros a Ha; exact (GzCallConcP.gzc_rclient_mono (LB ++ LBL) (LB ++ LBL) (bv_unsigned sp)
                                  (bv_unsigned sp - 48) a (HWC a Ha) ltac:(lia) (fun H => H))).
      destruct HA01 as [A0|A1].
      +  
        assert (Hok : gz_err g = 0 \/ gz_err g = -5 \/ gz_have g <> 0).
        { rewrite A0 in RF. cbn [Z.eqb] in RF. rewrite andb_true_r in RF.
          destruct (Z.eq_dec (gz_have g) 0) as [H0|H0]; [| right; right; exact H0].
          rewrite H0 in RF. cbn [Z.eqb] in RF. rewrite andb_true_r in RF.
          unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in RF.
          destruct (Z.eqb_spec (gz_err g) 0) as [E0|N0]; [left; exact E0|].
          destruct (Z.eqb_spec (gz_err g) (-5)) as [E5|N5]; [right; left; exact E5|]. cbn in RF. discriminate. }
        apply (GzErrNullP.zliftS_run_eq _ (fun hk => ZIface.sbind (RM f sf len hk g) (KR hk)) d st _ _).
        { exact (gzread_m_go0 f sf len g (ZHooksS.gs0 d) HMd RF A0
                   ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia)). }
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (rdt_frame_w ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) w1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo _ ST LOS MI).
        intros m0 junk MU WM MI0 ST0 FR.
        destruct (PUSH m0 MU WM) as (Hrep0 & BC0).
        pose proof Hrep0 as (pa' & ma' & ia' & oa' & nx' & sx' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1'
                             & pad2' & zr1' & zr2' & _ & Hc' & L1' & L2' & L3' & L4' & _).
        apply (GzReadTopW1.rdt_pass0 ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 w1 (Z_to_bv 64 len)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 p len g pa' ma' ia' oa' nx' sx' jk'
                 hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2' _ Hp HPH HEr ltac:(lia)
                 ltac:(clear - Hrange; unfold GzReadM.GZ_RD_LEN_MAX in Hrange; lia) eq_refl HMd A0 Hok Hc' L1' L2' L3' L4').
        intros a3' a4'.
        apply evt_done.
        assert (PRE1 : GzZrC0.ZCPRE (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B)
          by exact (GzZrC9a.zpre_push Dx GzReadPW2.GZREADX_TICKS_W (Dx - 48) 0 m m0 st d LB LBL ra ra sp tp fc lo B PRE
                      ltac:(lia) ltac:(lia) ltac:(unfold GzReadPW2.GZREADX_TICKS_W; lia)
                      ltac:(unfold GzReadPW2.GZREADX_TICKS_W in Hbud; lia) HRA MU WM MI0 ST0).
        assert (PRER : GzZrC0.ZCPRE Dr GzReadPW2.GZREAD_TICKS_W m0 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzread + 136))
                         (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B)
          by exact (GzZrC9a.zpre_push Dx GzReadPW2.GZREADX_TICKS_W Dr GzReadPW2.GZREAD_TICKS_W m m0 st d LB LBL ra
                      (Z_to_bv 64 (AddrPS.f_gzread + 136)) sp tp fc lo B PRE HDr0 HDr
                      ltac:(unfold GzReadPW2.GZREADX_TICKS_W; lia)
                      ltac:(unfold GzReadPW2.GZREADX_TICKS_W, GzReadPW2.GZREAD_TICKS_W in *; lia) rd_ra_even MU WM MI0 ST0).
        abstract (exact (step_read m st d LB LBL ra sp gp tp fc lo B p g w1 b len f sf s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 junk m0 m0 st d LBL fc g (fun _ => False) t0 t1 t2 a3' a4' a5 a6 a7 s2 s3 t3 t4 t5 t6 F
                 PRE MU WM Hb Hrange Hf Hsf Hp HPH HW W2
                 (GzZrC1b.cpost_refl (Dx - 48) 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
                    (fun _ => False) PRE1 ltac:(lia))
                 (fun a Ha => False_ind _ Ha)
                 (fun x e k _ _ Ekx => LibBlkMap.bmap_In _ _ _ _ Ekx)
                 (Z.le_refl _) FR (fun a Ha => Ha) (fun b0 _ _ => eq_refl) OLD PRER Hrep0 HIH
                 HRH HWQ HUI HMO HWB HCOPY HEA HBND HSZ Hd (conj BC0 (proj2 HBP)) HLOC Hb0 HPRL
                 PRE1 (Z.le_refl _) eq_refl eq_refl (fun a Ha => rd_fp_in_blks LB LBL m d p g a Hrep Ha)
                 (GzReadTopE.rd_bkeep_refl d LBL _) HIH (fun x e _ H => H))).
      + exfalso. clear - A0x A1. lia.
  Qed.
End ReadTop.
