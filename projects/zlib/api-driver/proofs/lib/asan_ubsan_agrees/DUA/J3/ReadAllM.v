(* g-residue            (J3-B, EquivDA's read_all; DEV): Spec/RSimProg's read_all_sim with ONE more premise on the
   malloc pair, 1 <= n. The ASan allocator pair (DUA/PairAInst, through RXcap_A) asks 1 <= n, while RSimProg's Driver
   hypothesis Hm quantifies over n = 0 too; read_all itself only asks 65536 * 2^k bytes. The text is RSimProg.v's
   Driver part (CK .. read_all_sim, lines 854-996) with that premise threaded through malloc_sim0'; nothing else
   changes. NEW. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MPaths STree Stdio Adapter Driver StepB
  EquivShared EquivProg RSim MI_Inv LB_Inv LB_Sum SizeHist FreshIface HarnessC RSimProg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := Monad.M.

Section ReadAllM.
Context {S1 S2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
#[local] Notation rsim := (rsim step1 step2 nexit nexit Phi1 Phi2).
#[local] Notation rsimeq := (rsimeq step1 step2 Phi1 Phi2).
#[local] Notation rel := (@rel S1 S2).
Context {P1 P2 : Type}.
Variables (io1_ : IOStyle S1) (io2_ : IOStyle S2).
Variables (malloc1 : Z -> M S1 (option P1)) (malloc2 : Z -> M S2 (option P2)).
Variables (free1 : P1 -> M S1 unit) (free2 : P2 -> M S2 unit).
Variables (fresh1 : S1 -> S1 -> P1 -> bool) (fresh2 : S2 -> S2 -> P2 -> bool).
Variables (rs1 rs2 : Z).
Variable RX : Z -> Z -> list (P1 * P2 * Z) -> rel.
Variables (QOV CMAX : Z).
Variable RUNX : Z.
Hypothesis HRUNX : 0 <= RUNX.

Definition CKM (k : nat) : Z := 65536 * (2 ^ (Z.of_nat k + 1) - 1) + QOV * (Z.of_nat k + 1).
Definition CDONEM : Z := CKM 10.
Hypothesis HQ0 : 0 <= QOV.
Hypothesis HCMAX : CDONEM + MAX_INPUT + QOV + RUNX <= CMAX.

#[local] Notation sizes := (map (@snd (P1 * P2) Z)).
#[local] Notation xsz := (xsz (P1:=P1) (P2:=P2)).
#[local] Notation Qm := (Qm RX QOV fresh1 fresh2).
(** THE CHANGE: the malloc pair is asked for 1 <= n only *)
Hypothesis HmM : forall C k X n s10 s20, 1 <= n -> 0 <= n <= REQMAX -> HISTOK (n :: sizes X) -> FPRE (xsz X) k n ->
  C + n + QOV <= CMAX ->
  rsim (fun s1 mo1 s2 mo2 => s1 = s10 /\ s2 = s20 /\ RX C k X s1 mo1 s2 mo2) (malloc1 n) (malloc2 n) (Qm C k X n s10 s20).
Hypothesis Hf : forall C k X p q n, rsim (RX C k ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX C k X).
Hypothesis Hperm : forall C k X Y s1 mo1 s2 mo2, Permutation X Y -> RX C k X s1 mo1 s2 mo2 -> RX C k Y s1 mo1 s2 mo2.
Hypothesis Hmono : forall C C' k k' X s1 mo1 s2 mo2, C <= C' -> k <= k' -> RX C k X s1 mo1 s2 mo2 -> RX C' k' X s1 mo1 s2 mo2.
Hypothesis Hdiag : forall C k X d, diag_short d -> rsimeq (RX C k X) (io_diag io1_ d) (io_diag io2_ d) (fun _ => RX C k X).
Hypothesis Hopen : forall C k X path, rsimeq (RX C k X) (msys (NOpenR path) dec_open) (msys (NOpenR path) dec_open) (fun _ => RX C k X).
(*            u1: read_all opens with NOpenR on lps          (       or2, the #2049 read-only open node) *)
Hypothesis Hclose : forall C k X fd, rsimeq (RX C k X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => RX C k X).
Hypothesis Hread : forall C k X fd buf1 buf2 cnt, 0 <= cnt < 2^64 ->
  rsimeq (RX C k X) (msys (NRead fd buf1 cnt) (dec_read buf1 cnt)) (msys (NRead fd buf2 cnt) (dec_read buf2 cnt))
         (fun a => match a with RdData bs => fun s1 mo1 s2 mo2 => RX C k X s1 mo1 s2 mo2 /\ zlength bs <= cnt | RdErr _ => RX C k X end).

Lemma malloc_sim0M : forall C k X n, 1 <= n -> 0 <= n <= REQMAX -> HISTOK (n :: sizes X) -> FPRE (xsz X) k n -> C + n + QOV <= CMAX ->
  rsim (RX C k X) (malloc1 n) (malloc2 n)
       (fun r1 r2 => match r1, r2 with
                     | Some p, Some q => fun s1 mo1 s2 mo2 => RX (C + n + QOV) (k + 1) ((p, q, n) :: X) s1 mo1 s2 mo2 /\ n < 2^63
                     | _, _ => fun _ _ _ _ => False
                     end).
Proof.
  intros C k X n H1 Hn HK0 HF HC. apply rsim_pointwise. intros s10 mo10 s20 mo20 HR.
  eapply rsim_conseq; [apply (HmM C k X n s10 s20 H1 Hn HK0 HF HC)| intros ? ? ? ? (-> & -> & -> & ->); auto|].
  intros [p|] [q|] ? ? ? ? HQ; cbn [RSimProg.Qm] in HQ |- *; try exact HQ. destruct HQ as (A & B & _). auto.
Qed.

Lemma kbound12M (k : nat) : (k <= 10)%nat -> Z.of_nat k + 1 <= 12. Proof. lia. Qed.

Lemma pow2_le_1024M : forall k, (k <= 10)%nat -> 1 <= 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. split; [pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); lia|]. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.

Lemma CKM_succ : forall k, CKM (S k) = CKM k + 65536 * 2 ^ Z.of_nat k * 2 + QOV.
Proof.
  intros k. unfold CKM. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat k) + 1) with (Z.succ (Z.succ (Z.of_nat k))) by lia.
  replace (Z.of_nat k + 1) with (Z.succ (Z.of_nat k)) by lia. rewrite !Z.pow_succ_r by lia. lia.
Qed.
Lemma CKM_le : forall k, (k <= 10)%nat -> CKM k <= CDONEM.
Proof.
  intros k Hk. unfold CDONEM, CKM. pose proof (pow2_le_1024M k Hk) as P.
  assert (2 ^ (Z.of_nat k + 1) <= 2 ^ (Z.of_nat 10 + 1)) by (apply Z.pow_le_mono_r; lia). nia.
Qed.
Lemma CKM_0 : CKM 0 = 0 + 65536 + QOV. Proof. unfold CKM. cbn. lia. Qed.

Definition rd_relM (st1 : @rd_st P1) (st2 : @rd_st P2) : rel := fun s1 mo1 s2 mo2 =>
  rd_cap st2 = rd_cap st1 /\ rd_content st2 = rd_content st1
  /\ zlength (rd_content st1) <= rd_cap st1 /\ exists k, (k <= 10)%nat /\ rd_cap st1 = 65536 * 2 ^ Z.of_nat k
  /\ RX (CKM k) (Z.of_nat k + 1) [(rd_buf st1, rd_buf st2, rd_cap st1)] s1 mo1 s2 mo2.

Definition QRM (r1 : @rd_result P1) (r2 : @rd_result P2) : rel :=
  match r1, r2 with
  | RdExit, RdExit => fun s1 mo1 s2 mo2 => exists C' k' X', RX C' k' X' s1 mo1 s2 mo2
  | RdDone b1 c1, RdDone b2 c2 => fun s1 mo1 s2 mo2 => (exists cap, RX CDONEM 12 [(b1, b2, cap)] s1 mo1 s2 mo2 /\ (exists j, (j <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat j)) /\ c2 = c1 /\ zlength c1 <= MAX_INPUT
  | _, _ => fun _ _ _ _ => False
  end.

Local Ltac ret_rel := apply rsim_ret; intros ? ? ? ? HH.

Lemma HISTOK_amb0M n (Z : list Z) : (length Z <= 3)%nat -> HISTOK (n :: Z).
Proof. intros HL. apply (HISTOK_amb n [] Z); [apply Forall_nil| unfold BCs, zsum; cbn; unfold HB; lia| unfold N4s, N24s, zcount, zlen; cbn; lia| exact HL]. Qed.

Lemma read_loop_body_simM : forall fd path st1 st2, zlength path <= PIECE_MAX ->
  rsim (rd_relM st1 st2) (read_loop_body io1_ malloc1 free1 rs1 fd path st1) (read_loop_body io2_ malloc2 free2 rs2 fd path st2)
       (fun r1 r2 => match r1, r2 with
                     | inl st1', inl st2' => rd_relM st1' st2'
                     | inr res1, inr res2 => QRM res1 res2
                     | _, _ => fun _ _ _ _ => False
                     end).
Proof.
  intros fd path st1 st2 Hpath. unfold read_loop_body.
  apply rsim_pointwise. intros s10 mo10 s20 mo20 (Ecap & Ect & Hlen & (k & Hk & Hcap & Ho0)). rewrite Ecap, Ect.
  pose proof (pow2_le_1024M k Hk) as Hp2.
  eapply rsim_bind with
    (Q1 := fun g1 g2 => match g1, g2 with
                       | None, None => fun s1 mo1 s2 mo2 => exists C' k' X', RX C' k' X' s1 mo1 s2 mo2
                       | Some st1', Some st2' => fun s1 mo1 s2 mo2 => rd_relM st1' st2' s1 mo1 s2 mo2 /\ rd_content st1' = rd_content st1 /\ zlength (rd_content st1) < rd_cap st1'
                       | _, _ => fun _ _ _ _ => False
                       end).
  { destruct (Z.eqb_spec (zlength (rd_content st1)) (rd_cap st1)) as [Heq|Hne].
    - destruct (Z.leb_spec MAX_INPUT (rd_cap st1)) as [Hbig|Hsmall].
      + eapply rsim_bind; [eapply rsim_pre; [apply Hdiag; exact I| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]|].
        intros ? ?. apply rsim_pure. intros _. ret_rel. exists (CKM k), (Z.of_nat k + 1), [(rd_buf st1, rd_buf st2, rd_cap st1)]. exact HH.
      + assert (Hk9 : (k <= 9)%nat).
        { destruct (Nat.le_gt_cases k 9) as [|Hgt]; [assumption|]. exfalso. assert (k = 10%nat) as -> by lia. unfold MAX_INPUT in Hsmall. cbn in Hcap. lia. }
        assert (HCk : CKM k + rd_cap st1 * 2 + QOV <= CMAX).
        { pose proof (CKM_le (S k) ltac:(lia)) as L. rewrite CKM_succ in L. rewrite Hcap. unfold MAX_INPUT in HCMAX. lia. }
        eapply rsim_bind. { eapply (rsim_pre _ _ _ _ _ _ (RX (CKM k) (Z.of_nat k + 1) [(rd_buf st1, rd_buf st2, rd_cap st1)])); [apply malloc_sim0M; [rewrite Hcap; lia| unfold REQMAX, MAX_INPUT in *; lia| apply HISTOK_amb0M; cbn; lia| unfold FPRE; cbn [xsz map snd]; rewrite Hcap; nia| exact HCk]| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]. }
        intros [nb1|] [nb2|]; cbn beta iota; [| apply rsim_false| apply rsim_false| apply rsim_false].
        * eapply rsim_seq.
          { eapply rsim_pre; [apply (Hf (CKM k + rd_cap st1 * 2 + QOV) (Z.of_nat k + 1 + 1) [(nb1, nb2, rd_cap st1 * 2)] (rd_buf st1) (rd_buf st2) (rd_cap st1))|]. intros ? ? ? ? [Ho _]. eapply Hperm; [apply perm_swap| exact Ho]. }
          intros _ _. ret_rel. cbn. unfold rd_relM. cbn.
          splits; auto; try lia.
          exists (S k). split; [lia|]. split; [rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia|].
          rewrite CKM_succ, <- Hcap, Nat2Z.inj_succ. replace (Z.succ (Z.of_nat k) + 1) with (Z.of_nat k + 1 + 1) by lia. exact HH.
    - ret_rel. destruct HH as (-> & -> & -> & ->). unfold rd_relM. splits; auto; try lia. exists k; auto. }
  intros [st1'|] [st2'|]; cbn beta iota; [| apply rsim_false| apply rsim_false| ret_rel; exact HH].
  apply rsim_pointwise. intros s11 mo11 s21 mo21 ((Ecap' & Ect' & Hlen' & (k' & Hk' & Hcap' & Ho)) & Hct & Hlt). rewrite Ecap', Ect', Hct.
  pose proof (pow2_le_1024M k' Hk') as Hp2'.
  set (want0 := rd_cap st1' - zlength (rd_content st1)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 <= want <= want0 /\ want < 2^64). { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1' - zlength (rd_content st1))); lia. }
  eapply rsim_bind_eq.
  { eapply rsim_pre; [apply (Hread (CKM k') (Z.of_nat k' + 1) [(rd_buf st1', rd_buf st2', rd_cap st1')] fd _ _ want); lia|].
    intros ? ? ? ? (-> & -> & -> & ->). exact Ho. }
  intros [e|bs]; cbn beta iota.
  - eapply rsim_bind; [apply Hdiag; exact Hpath|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists (CKM k'), (Z.of_nat k' + 1), [(rd_buf st1', rd_buf st2', rd_cap st1')]. exact HH.
  - destruct (length bs =? 0)%nat eqn:C.
    + ret_rel. destruct HH as [Ho' _]. cbn. split; [exists (rd_cap st1'); split; [eapply Hmono; [apply (CKM_le k' Hk')| apply kbound12M; exact Hk'| exact Ho']| exists k'; auto]|]. split; [reflexivity|]. unfold MAX_INPUT in *. lia.
    + ret_rel. destruct HH as [Ho' Hbs]. unfold rd_relM. cbn. rewrite zlength_app', zlength_u8s', ?Hct. splits; auto; [lia| exists k'; auto].
Qed.

Lemma read_all_simM : forall path, zlength path <= PIECE_MAX ->
  rsim (RX 0 0 []) (read_all io1_ malloc1 free1 rs1 path) (read_all io2_ malloc2 free2 rs2 path) QRM.
Proof.
  intros path Hpath. unfold read_all.
  eapply rsim_bind_eq; [apply Hopen|]. intros [e|fd]; cbn beta iota.
  - eapply rsim_bind; [apply Hdiag; exact Hpath|]. intros ? ?. apply rsim_pure. intros _. ret_rel. exists 0, 0, []. exact HH.
  - assert (HC0 : 0 + 65536 + QOV <= CMAX).
    { pose proof (CKM_le 0 ltac:(lia)) as L. rewrite CKM_0 in L. unfold MAX_INPUT in HCMAX. lia. }
    eapply rsim_bind; [apply malloc_sim0M; [lia| unfold REQMAX; lia| apply HISTOK_amb0M; cbn; lia| unfold FPRE, C31, C40, C44; cbn; rewrite ?cntr_nil; lia| exact HC0]|]. intros [buf1|] [buf2|]; cbn beta iota; [| apply rsim_false| apply rsim_false| apply rsim_false].
    eapply rsim_bind.
    + eapply rsim_pre.
      * apply (rsim_loop step1 step2 nexit nexit Phi1 Phi2 rd_relM QRM).
        intros st1 st2. eapply rsim_post; [apply read_loop_body_simM; exact Hpath|]. intros [st1'|r1] [st2'|r2] s1 mo1 s2 mo2 H; exact H.
      * intros s1 mo1 s2 mo2 [Ho _]. unfold rd_relM. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. exists 0%nat. split; [lia|]. split; [reflexivity|]. rewrite CKM_0. cbn [Z.of_nat Z.add]. exact Ho.
    + intros [|buf1' c1] [|buf2' c2]; cbn beta iota; [ret_rel; exact HH| apply rsim_false| apply rsim_false|].
      apply rsim_pure_r. intros [-> Hlen].
      eapply rsim_bind with (Q1 := fun _ _ s1 mo1 s2 mo2 => exists cap, RX CDONEM 12 [(buf1', buf2', cap)] s1 mo1 s2 mo2 /\ (exists j, (j <= 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat j)).
      { apply rsim_exI. intros cap. apply rsim_pure_r. intros Hj. eapply rsim_post; [apply Hclose|]. intros ? ? ? ? ? ? [_ HR]. exists cap. split; [exact HR| exact Hj]. }
      intros ? ?. ret_rel. cbn. auto.
Qed.
End ReadAllM.
