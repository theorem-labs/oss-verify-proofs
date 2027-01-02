(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Export PA_fr_lib.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

 
Lemma rw_cells_rejunk : forall m m' A n (bs : list byte),
  rw_cells psegsS m A [CB n bs] -> (forall i, 0 <= i < Z.of_nat n -> exists b, m' (wa (A + i)) = Some b) ->
  (forall i, 0 <= i < Z.of_nat n -> wview psegsS m' (wa (A + i)) <> None) ->
  exists bs', rw_cells psegsS m' A [CB n bs'].
 
  Proof.
  intros m m' A n bs [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)] SOME WV. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B1, B2. rewrite app_nil_r in B1, B2. cbn [cells_size csize Nat.add] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  assert (G : forall k, (k <= n)%nat -> exists bs', length bs' = k /\ forall i, (i < k)%nat -> mrd psegsS m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi; lia.
    - destruct (IH ltac:(lia)) as (bs' & Hlen & Hbs).
      destruct (SOME (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split. { rewrite length_app; cbn; lia. }
      intros i Hi. destruct (Nat.eqb_spec i k).
      + subst i. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. cbn. unfold mrd. rewrite Hb. reflexivity.
      + rewrite nth_error_app1 by lia. apply Hbs. lia. }
  destruct (G n ltac:(lia)) as (bs' & Hlen & Hbs). exists bs'.
  split; [split; [cbn; split; [exact Hlen| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [exact B0|]. split; [rewrite Hlen; rewrite L in B1; exact B1|].
    intros i Hi. rewrite Hlen in Hi. apply Hbs. exact Hi.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV. exact Hi.
Qed.    

Lemma in_lib_arena : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

 
Lemma scratch_ok_frame {rc : runConstT} : forall st L m m' W lo hi (d d' : DS) LA,
  scratch_ok m d LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
  munch W m m' -> wmono psegsS m m' -> wbelow W lo hi -> ATOP <= lo -> d_t d' = d_t d ->
  scratch_ok m' d' LA.
 
  Proof.
  intros st L m m' W lo hi d d' LA (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) HP SUB MU WM WB CE ET.
  pose proof ATOP_lo as AL.
  assert (R : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP).
  { intros p A sz Hin. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hin)) as (R1 & _ & _ & R4 & _). cbn in R1, R4. lia. }
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (R _ _ _ I1) as R1. pose proof (R _ _ _ I2) as R2. pose proof (R _ _ _ I3) as R3.
  unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  unfold PDSL_STATICS in *.
  split; [eapply rw_cells_transport; [exact PC| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 8192; eapply wbelow_disjoint; [exact WB| lia]]|].
  split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 16384; eapply wbelow_disjoint; [exact WB| lia]]|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32768; eapply wbelow_disjoint; [exact WB| lia]].
Qed.

 
Lemma scratch_ok_dt : forall m (d d' : DS) LA, scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m d' LA.
Proof. intros m d d' LA SC ET. unfold scratch_ok in *. rewrite ET. exact SC. Qed.

 
Lemma hn_line_recast : forall m A hl, rw_cells psegsS m A [CB 248 hl] ->
  exists (hn : Z) (line : list byte), rw_cells psegsS m A [C8 (Z_to_bv 64 hn); CB 240 line].
 
  Proof.
    intros m A hl R.
    assert (L : length hl = 248%nat) by (destruct R as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    exists (zjunk (firstn 8 hl)), (skipn 8 hl).
    eapply rw_cells_recast; [exact R| cbn; rewrite length_skipn, L; split; [exact I| split; [reflexivity| exact I]]| | reflexivity].
    cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
    pose proof (junk8_C8 (firstn 8 hl) ltac:(rewrite length_firstn, L; reflexivity)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
    rewrite E1. apply firstn_skipn.
  Qed.

Section FrLib.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma presS_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
   
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.    

   
  Lemma presS_of_munch : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> munch W m m' -> wmono psegsS m m' ->
    wbelow W (ac_lo F) (ac_sp F + S_TR_FRAME) ->
    presS F (winSpS F) m m'.
   
  Proof.
    intros F st L m m' W HP CE MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winSpS, winFS, winTRS, S_TR_FRAME, PRELRO_LO in *; [lia| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - unfold GLOBALS_TOP in HC. lia.
  Qed.

   
  Lemma presS_of_munch2 : forall F st L m m' W,
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegsS m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F + S_TR_FRAME) \/ (PLIB_W_LO <= fst iv /\ snd iv <= PLIB_W_HI)) W ->
    presS F (winSpS F) m m'.
   
  Proof.
    intros F st L m m' W HP CE LS MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ ac_sp F + S_TR_FRAME <= x) -> ~ (PLIB_W_LO <= x < PLIB_W_HI) -> outside W x).
    { intros x Hx Nx. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IH; exact F2]. }
    unfold pclientS, PRELRO_LO, winSpS, winFS, winTRS, plib_wS, PLIB_W_LO, PLIB_W_HI, GLOBALS_TOP in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; clear -H1 H2 AL CE LS; unfold S_TR_FRAME, S_DS_FRAME in *; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      apply OUT; clear -Hr R1 R4 R5 AL CE LS; unfold S_TR_FRAME in *; lia.
    - apply OUT; clear -HC NU AL CE LS; unfold S_TR_FRAME in *; lia.
  Qed.

  

  Lemma presS_of_rpres : forall F st L (X : Z -> Prop) m m',
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F) (ac_sp F) X m m' -> ATOP <= ac_sp F - S_DS_FRAME ->
    (forall a, X a -> winFS F a \/ plib_wS a) -> presS F (winSpS F) m m'.
   
  Proof.
    intros F st L X m m' HP PR CE HX a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + left. unfold winSpS, winFS, winTRS, S_TR_FRAME in *. lia.
      + right; right; exact HC.
      + right; left. unfold plib_wS, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. pose proof (HX a Xa) as WU.
      unfold pclientS, PRELRO_LO, winSpS, winFS, winTRS, S_TR_FRAME, S_DS_FRAME, plib_wS, ralloc_static, GLOBALS_TOP, PLIB_W_LO, PLIB_W_HI,
        RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 WU AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear -Hr R1 R4 R5 WU AL CE. lia.
      + clear -HC NU WU AL CE. lia.
  Qed.

   
  Lemma presS_winVS_winFS : forall F m m', presS F (winVS F) m m' -> presS F (winSpS F) m m'.
   
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. unfold winVS, winSpS, winFS, winTRS, S_TR_FRAME, S_V_OFF in *. lia.
  Qed.
  Lemma presS_none_winFS : forall F m m', presS F (fun _ => False) m m' -> presS F (winSpS F) m m'.
   
  Proof.
    intros F m m' H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC]. split; [exact H1| intros X; exact X].
  Qed.

  

  Lemma sprivS_frame : forall F s sv m m' W,
    sprivS F s sv m -> munch W m m' -> wmono psegsS m m' ->
    disjoint_from W (ac_sp F) S_V_OFF -> disjoint_from W (ac_sp F + S_SAVES_OFF) (S_TR_FRAME - S_SAVES_OFF) ->
    sprivS F s sv m'.
   
  Proof.
    intros F s sv m m' W ((scr & S1) & S2 & (line & S3) & S4) MU WM D1 D2.
    unfold SCONSTS in S2. unfold sprivS, SCONSTS.
    unfold S_V_OFF, S_SAVES_OFF, S_TR_FRAME, S_S_OFF, S_BAND_OFF in *.
    split; [| split; [| split]].
    - exists scr. eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| lia|].
      replace (Z.of_nat (cells_size [CB 72 scr])) with 72 by reflexivity. lia.
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. rewrite const_cellsS_size.
      eapply disjoint_from_sub; [exact D1| lia| cbn; lia].
    - exists line. eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D1| lia|].
      replace (Z.of_nat (cells_size [CB 240 line])) with 240 by reflexivity. lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D2| lia|].
      unfold sv_cellsS, saves_cells. cbn. lia.
  Qed.

  

  Lemma sprivS_presS : forall F (Wn : Z -> Prop) s sv m m',
    sprivS F s sv m -> presS F Wn m m' ->
    (forall a, Wn a -> winArmS F a \/ winTRS F a) ->
    0 <= ac_sp F -> ac_sp F + S_TR_FRAME <= 2^64 ->
    sprivS F s sv m'.
   
  Proof.
    intros F Wn s sv m m' ((scr & S1) & S2 & (line & S3) & S4) PR HW SP0 SPB.
    assert (T : forall A cs, rw_cells psegsS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_TR_FRAME ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA NW. unfold S_TR_FRAME, S_DS_FRAME in *. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [unfold S_DS_FRAME; lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [unfold S_DS_FRAME; lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold SCONSTS in S2. unfold sprivS, SCONSTS.
    assert (NWV : forall lo hi, ac_sp F <= lo -> hi <= ac_sp F + S_V_OFF \/ ac_sp F + S_SAVES_OFF <= lo ->
              forall a, lo <= a < hi -> ~ Wn a).
    { intros lo hi L1 L2 a Ha Wa. destruct (HW a Wa) as [X|X];
        unfold winArmS, winVS, winDS, winTRS, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, S_SAVES_OFF in *; lia. }
    split; [| split; [| split]].
    - exists scr. apply (T _ _ S1); [lia| | apply NWV; unfold S_V_OFF; [lia| left; replace (Z.of_nat (cells_size [CB 72 scr])) with 72 by reflexivity; lia]].
      replace (Z.of_nat (cells_size [CB 72 scr])) with 72 by reflexivity. unfold S_TR_FRAME. lia.
    - apply (T _ _ S2); rewrite ?const_cellsS_size; unfold S_BAND_OFF, S_TR_FRAME; cbn; [lia| lia|].
      apply NWV; [lia| left; unfold S_V_OFF; lia].
    - exists line. apply (T _ _ S3); replace (Z.of_nat (cells_size [CB 240 line])) with 240 by reflexivity; unfold S_S_OFF, S_TR_FRAME; [lia| lia|].
      apply NWV; [lia| left; unfold S_V_OFF; lia].
    - apply (T _ _ S4); unfold sv_cellsS, saves_cells, S_SAVES_OFF, S_TR_FRAME; cbn; [lia| lia|].
      apply NWV; [lia| right; unfold S_SAVES_OFF; lia].
  Qed.

   
  Lemma sprivS_presS_none : forall F s sv m m',
    sprivS F s sv m -> presS F (fun _ => False) m m' -> 0 <= ac_sp F -> ac_sp F + S_TR_FRAME <= 2^64 -> sprivS F s sv m'.
   
  Proof.
    intros F s sv m m' ((scr & S1) & S2 & (line & S3) & S4) PR SP0 SPB.
    assert (T : forall A cs, rw_cells psegsS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + S_TR_FRAME -> rw_cells psegsS m' A cs).
    { intros A cs [[Hwf HB] HW0] LoA HiA. unfold S_TR_FRAME, S_DS_FRAME in *. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
        rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
        destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [unfold S_DS_FRAME; lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
      - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
        destruct (PR (A + i) ltac:(lia) ltac:(left; split; [unfold S_DS_FRAME; lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi. }
    unfold SCONSTS in S2. unfold sprivS, SCONSTS.
    split; [exists scr; apply (T _ _ S1); [lia| replace (Z.of_nat (cells_size [CB 72 scr])) with 72 by reflexivity; unfold S_TR_FRAME; lia]|].
    split; [apply (T _ _ S2); rewrite ?const_cellsS_size; unfold S_BAND_OFF, S_TR_FRAME; cbn; lia|].
    split; [exists line; apply (T _ _ S3); replace (Z.of_nat (cells_size [CB 240 line])) with 240 by reflexivity; unfold S_S_OFF, S_TR_FRAME; lia|].
    apply (T _ _ S4); unfold sv_cellsS, saves_cells, S_SAVES_OFF, S_TR_FRAME; cbn; lia.
  Qed.
End FrLib.
