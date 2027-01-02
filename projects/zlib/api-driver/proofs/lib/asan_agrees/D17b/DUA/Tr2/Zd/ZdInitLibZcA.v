(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitLibZcA.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed (                    ): the 16-case slot split is the four-way destruct as one sentence, then the same per-case tail (cbn; N.eqb_spec destructs; repeat split) as 16 single-goal sentences (a106: one sentence 2.73 s); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (zc item 3, deflateInit2_ at zlib's own hooks): the zc twin of my ZdInitLibA (                 , then
   by hand): the four array grants as options at HKA_ZC, no block header. An outcome is None (denied) or Some (pointer,
   block address = the grant's value, the body's bytes); its table entry [onbA], heap block [onlA], value [ovalA] and
   deflateEnd slot [oentA]. The five new entries, newest first, as the table ([nb5A]) and the heap list ([nl5A]) hold
   them; their lookups, ids, and removal by deflateEnd's frees. Two bundles the zc chain threads where the fa chain
   threads one fact: [aefE] =          's cells AND errno's cell (zcalloc writes errno on a denial), [hook_ciZ] =
   A_hookStmt.hook_ciA AND errno's client row (ZcHookA.zc_ci_errnoA). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelU ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import ZdInitEndZcA1 ZdInitEndZcA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitOkA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_diStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).

Definition isnoneA (o : og) : bool := match o with None => true | Some _ => false end.
Definition ovalA (o : og) : Z := match o with Some (_, A, _) => A | None => 0 end.
Definition onlA (o : og) (sz : Z) : list ablk3 := match o with Some (p, A, _) => [(p, A, sz)] | None => [] end.
Definition onbA (o : og) (t sz : Z) : list (N * (aptrA * Z)) :=
  match o with Some (p, _, _) => [(Z.to_N t, (p, sz))] | None => [] end.
Definition oentA (o : og) (t sz : Z) : option (N * ablk3) :=
  match o with Some (p, A, _) => Some (Z.to_N t, (p, A, sz)) | None => None end.
Definition obodyA (m : mem) (o : og) (n : nat) : Prop :=
  match o with Some (_, A, b) => rw_cells psegs m A [CB n b] /\ length b = n | None => True end.

(**          's cells and errno's cell *)
Definition aefE (m : mem) (d : dstate aptrA DslZlib.zt DslZlib.zobj) : Prop :=
  aef_cells psegs PAEF_BLOCK PAEF_EXT m d
  /\ exists errv, rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A [C4 errv].

(** A_hookStmt.hook_ciA and errno's client row *)
Definition hook_ciZ (CI : list (Z * Z)) : Prop :=
  A_hookStmt.hook_ciA CI
  /\ exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.

(** three adjacent writable ranges are one *)
Lemma wr_at_join3Z : forall (m : mem) a n1 n2 n3, wr_at psegs m a n1 -> wr_at psegs m (a + n1) n2 ->
  wr_at psegs m (a + n1 + n2) n3 -> 0 <= n1 -> 0 <= n2 -> 0 <= n3 -> wr_at psegs m a (n1 + n2 + n3).
Proof.
  intros m a n1 n2 n3 (A0 & A1 & A) (B0 & B1 & B) (C0 & C1 & C) N1 N2 N3.
  split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z_lt_le_dec i n1) as [I1|I1]; [apply A; lia|].
  destruct (Z_lt_le_dec i (n1 + n2)) as [I2|I2].
  - replace (a + i) with (a + n1 + (i - n1)) by lia. apply B. lia.
  - replace (a + i) with (a + n1 + n2 + (i - n1 - n2)) by lia. apply C. lia.
Qed.

(** the z_stream's 112 bytes writable, from its three pieces' cells *)
Lemma strm_wr_atZ : forall (m : mem) pv j0 msg st zah zfh opq j1,
  rw_cells psegs m pv [CB 48 j0] -> rw_cells psegs m (pv + 48) (A_diStmt.adi_strm msg st zah zfh opq) ->
  rw_cells psegs m (pv + 88) [CB 24 j1] -> wr_at psegs m pv 112.
Proof.
  intros m pv j0 msg st zah zfh opq j1 [_ Wa] [_ Wb] [_ Wc].
  unfold A_diStmt.adi_strm in Wb. cbn [cells_size csize Nat.add] in Wa, Wb, Wc.
  change (Z.of_nat 48) with 48 in Wa. change (Z.of_nat 40) with 40 in Wb. change (Z.of_nat 24) with 24 in Wc.
  change 112 with (48 + 40 + 24). apply wr_at_join3Z; [exact Wa| exact Wb| | lia| lia| lia].
  replace (pv + 48 + 40) with (pv + 88) by lia. exact Wc.
Qed.

(** both carried by stores that miss them (                           ) *)
Lemma aefE_munchI : forall W (m m' : word -> option byte) d,
  aefE m d -> munch W m m' -> wmono psegs m m' ->
  (forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096)
               \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A <= X
                   /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A + 4) -> disjoint_from W X n) ->
  aefE m' d.
Proof.
  intros W m m' d (A & errv & E) MU WM DJ. split.
  - apply (ZdInitOkA2.aef_cells_munchI W m m' d A MU WM). intros X n H. apply DJ. destruct H as [H|H]; [left| right; left]; exact H.
  - exists errv. eapply rw_cells_transport; [exact E| exact MU| exact WM|]. apply DJ. right; right. cbn. lia.
Qed.

(** the five new entries, newest first: pending_buf (tick 4), head (3), prev (2), window (1), the state (0) *)
Definition nb5A (ow op oh ob : og) (n : Z) (p0 : aptrA) (szW szH szB : Z) : list (N * (aptrA * Z)) :=
  onbA ob (ZdInitModelU.tk4 n) szB ++ onbA oh (ZdInitModelU.tk3 n) szH ++ onbA op (ZdInitModelU.tk2 n) szW
  ++ onbA ow (ZdInitModelU.tk1 n) szW ++ [(Z.to_N n, (p0, 1 * 5968))].
Definition nl5A (ow op oh ob : og) (p0 : aptrA) (A0 szW szH szB : Z) : list ablk3 :=
  onlA ob szB ++ onlA oh szH ++ onlA op szW ++ onlA ow szW ++ [(p0, A0, 1 * 5968)].

Lemma tk_valsA : forall n, 0 <= n -> n + 5 < 2^31 ->
  ZdInitModelU.tk1 n = n + 1 /\ ZdInitModelU.tk2 n = n + 2 /\ ZdInitModelU.tk3 n = n + 3 /\ ZdInitModelU.tk4 n = n + 4
  /\ ZdInitModelU.tk5 n = n + 5.
Proof.
  intros n H0 H1. unfold ZdInitModelU.tk5, ZdInitModelU.tk4, ZdInitModelU.tk3, ZdInitModelU.tk2, ZdInitModelU.tk1.
  assert (M : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x)
    by (intros x Hx; unfold DslBytes.m32, DslBytes.ones32; change 4294967295 with (Z.ones 32);
        rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (M (n + 1)) by lia. rewrite (M (n + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1)) by lia.
  rewrite (M (n + 1 + 1 + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1 + 1 + 1)) by lia. lia.
Qed.

Lemma oval_entA : forall o t sz, oval (oentA o t sz) = ovalA o.
Proof. intros [[[p A] b]|] t sz; reflexivity. Qed.

Lemma oids_entA : forall o t sz, oids (oentA o t sz) = map fst (onbA o t sz).
Proof. intros [[[p A] b]|] t sz; reflexivity. Qed.

(** the model's frees ((ZdInitModelHzU.di_log_r req_zc)'s tail) as deflateEnd's slots free them *)
Lemma frees5A : forall (ow op oh ob : og) n szW szH szB,
  ZdEndWalkU.oZF (ZdInitModelU.ob (isnoneA ob) (ZdInitModelU.tk4 n))
  ++ ZdEndWalkU.oZF (ZdInitModelU.ob (isnoneA oh) (ZdInitModelU.tk3 n))
  ++ ZdEndWalkU.oZF (ZdInitModelU.ob (isnoneA op) (ZdInitModelU.tk2 n))
  ++ ZdEndWalkU.oZF (ZdInitModelU.ob (isnoneA ow) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]
  = map ZF (ofrees (oentA ob (ZdInitModelU.tk4 n) szB) (oentA oh (ZdInitModelU.tk3 n) szH)
                   (oentA op (ZdInitModelU.tk2 n) szW) (oentA ow (ZdInitModelU.tk1 n) szW) (Z.to_N n)).
Proof.
  intros ow op oh ob n szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|]; reflexivity.
Qed.

Lemma ofrees_nb5A : forall (ow op oh ob : og) n p0 szW szH szB,
  ofrees (oentA ob (ZdInitModelU.tk4 n) szB) (oentA oh (ZdInitModelU.tk3 n) szH) (oentA op (ZdInitModelU.tk2 n) szW)
         (oentA ow (ZdInitModelU.tk1 n) szW) (Z.to_N n)
  = map fst (nb5A ow op oh ob n p0 szW szH szB).
Proof.
  intros ow op oh ob n p0 szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|]; reflexivity.
Qed.

Lemma lbl_rel_appA : forall nb nl bl LBL, lbl_relA nb nl -> lbl_relA bl LBL -> lbl_relA (nb ++ bl) (nl ++ LBL).
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL H1 H2; cbn in H1 |- *; try contradiction; [exact H2|].
  destruct H1 as (E1 & E2 & H1). refine (conj E1 (conj E2 _)). exact (IH nl bl LBL H1 H2).
Qed.

Lemma lbl_rel_nb5A0 : forall (ow op oh ob : og) n p0 A0 szW szH szB,
  lbl_relA (nb5A ow op oh ob n p0 szW szH szB) (nl5A ow op oh ob p0 A0 szW szH szB).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|];
    cbn; repeat split.
Qed.

Lemma lbl_rel_nb5A : forall (ow op oh ob : og) n p0 A0 szW szH szB bl LBL, lbl_relA bl LBL ->
  lbl_relA (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB bl LBL H. apply lbl_rel_appA; [apply lbl_rel_nb5A0| exact H].
Qed.

(** freeing the front entries, in order, leaves the rest *)
Lemma front_remsA : forall nb nl (bl : list (N * (aptrA * Z))) LBL, lbl_relA nb nl ->
  bremsA (map fst nb) (nb ++ bl) = bl /\ lremsA (map fst nb) (nb ++ bl) (nl ++ LBL) = LBL.
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL H; cbn in H; try contradiction; [split; reflexivity|].
  destruct H as (_ & _ & H). cbn [map fst bremsA lremsA app].
  unfold bremA. cbn [blk_lookup blk_remove lremA]. rewrite N.eqb_refl. exact (IH nl bl LBL H).
Qed.

(** a lookup past entries with other ids *)
Lemma bmapA_appA : forall nb nl bl LBL i, lbl_relA nb nl -> ~ In i (map fst nb) ->
  bmapA (nb ++ bl) (nl ++ LBL) i = bmapA bl LBL i.
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL i H NI; cbn in H; try contradiction; [reflexivity|].
  destruct H as (_ & _ & H). cbn [map fst In] in NI. cbn [app bmapA].
  destruct (N.eqb_spec b i) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  apply IH; [exact H| intros X; apply NI; right; exact X].
Qed.

(** an optional slot after a prefix of other ids *)
Lemma oslot_midA : forall pre nlpre (o : og) t sz post nlpost, lbl_relA pre nlpre -> ~ In (Z.to_N t) (map fst pre) ->
  oslot (pre ++ onbA o t sz ++ post) (nlpre ++ onlA o sz ++ nlpost) (oentA o t sz).
Proof.
  intros pre nlpre [[[p A] b]|] t sz post nlpost H NI; [| exact I].
  cbn [oslot oentA]. rewrite (bmapA_appA pre nlpre _ _ _ H NI). cbn [onbA onlA app bmapA]. rewrite N.eqb_refl.
  reflexivity.
Qed.

Lemma nodup_app_introA {X : Type} : forall (l1 l2 : list X), List.NoDup l1 -> List.NoDup l2 ->
  (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|y l1 IH]; intros l2 N1 N2 D; [exact N2|].
  apply List.NoDup_cons_iff in N1 as [NI N1]. cbn [app]. apply List.NoDup_cons.
  - intros HX. apply in_app_or in HX as [HX|HX]; [exact (NI HX)| exact (D y (or_introl eq_refl) HX)].
  - apply IH; [exact N1| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the new ids: the five ticks, none of them an old id *)
Lemma nodup_nb5A : forall (ow op oh ob : og) n p0 szW szH szB (bl : list (N * (aptrA * Z))),
  0 <= n -> n + 5 < 2^31 -> ids_ok bl n -> List.NoDup (map fst (nb5A ow op oh ob n p0 szW szH szB ++ bl)).
Proof.
  intros ow op oh ob n p0 szW szH szB bl N0 N1 (FI & ND).
  destruct (tk_valsA n N0 N1) as (T1 & T2 & T3 & T4 & _).
  assert (NK : List.NoDup (map fst (nb5A ow op oh ob n p0 szW szH szB))
               /\ forall b, In b (map fst (nb5A ow op oh ob n p0 szW szH szB)) -> n <= Z.of_N b).
  { unfold nb5A. rewrite T1, T2, T3, T4.
    destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|];
      cbn [onbA app map fst];
      (split; [repeat (apply List.NoDup_cons; [cbn [In]; intros X;
                                               repeat (destruct X as [X|X]; [apply Z2N.inj in X; lia|]); exact X|]);
               apply List.NoDup_nil
              | intros b Hb; cbn [In] in Hb; repeat (destruct Hb as [<-|Hb]; [rewrite Z2N.id by lia; lia|]);
                destruct Hb]). }
  destruct NK as [NK1 NK2]. rewrite map_app. apply nodup_app_introA; [exact NK1| exact ND|].
  intros b Hb Hb'. apply NK2 in Hb. apply in_map_iff in Hb' as (x & Ex & Hx).
  pose proof (proj1 (Forall_forall _ _) FI x Hx) as R. cbv beta in R. rewrite Ex in R. lia.
Qed.

(** deflateEnd's four slots and the state's entry, looked up in the table with the five in front *)
Lemma oslots5A : forall (ow op oh ob : og) n p0 A0 szW szH szB bl LBL, 0 <= n -> n + 5 < 2^31 ->
  oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA ob (ZdInitModelU.tk4 n) szB)
  /\ oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA oh (ZdInitModelU.tk3 n) szH)
  /\ oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA op (ZdInitModelU.tk2 n) szW)
  /\ oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA ow (ZdInitModelU.tk1 n) szW)
  /\ bmapA (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (Z.to_N n)
     = Some (p0, A0, 1 * 5968).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB bl LBL N0 N1.
  destruct (tk_valsA n N0 N1) as (T1 & T2 & T3 & T4 & _).
  unfold nb5A, nl5A. rewrite T1, T2, T3, T4.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|].
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
  only 1: (cbn [oslot oentA onbA onlA app bmapA]; repeat match goal with |- context [N.eqb ?x ?y] => let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E]; [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end; repeat split).
Qed.

Lemma nul_ofA : forall (ow op oh ob : og), (isnoneA ow || isnoneA op || isnoneA oh || isnoneA ob)%bool = true ->
  ovalA ow = 0 \/ ovalA op = 0 \/ ovalA oh = 0 \/ ovalA ob = 0.
Proof.
  intros [[[? ?] ?]|] [[[? ?] ?]|] [[[? ?] ?]|] [[[? ?] ?]|] H; cbn in H; try discriminate; cbn;
    first [left; reflexivity| right; left; reflexivity| right; right; left; reflexivity| right; right; right; reflexivity].
Qed.

(** the heap blocks of the five *)
Lemma in_nl5A : forall (ow op oh ob : og) p0 A0 szW szH szB,
  In (p0, A0, 1 * 5968) (nl5A ow op oh ob p0 A0 szW szH szB)
  /\ (forall p A b, ow = Some (p, A, b) -> In (p, A, szW) (nl5A ow op oh ob p0 A0 szW szH szB))
  /\ (forall p A b, op = Some (p, A, b) -> In (p, A, szW) (nl5A ow op oh ob p0 A0 szW szH szB))
  /\ (forall p A b, oh = Some (p, A, b) -> In (p, A, szH) (nl5A ow op oh ob p0 A0 szW szH szB))
  /\ (forall p A b, ob = Some (p, A, b) -> In (p, A, szB) (nl5A ow op oh ob p0 A0 szW szH szB)).
Proof.
  intros ow op oh ob p0 A0 szW szH szB. unfold nl5A.
  split; [apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left;
          reflexivity|].
  split; [intros p A b ->; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app;
          left; left; reflexivity|].
  split; [intros p A b ->; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
  split; [intros p A b ->; apply in_or_app; right; apply in_or_app; left; left; reflexivity|].
  intros p A b ->; apply in_or_app; left; left; reflexivity.
Qed.

(** cells of a stored list: the one at index k, the first k, the rest *)
Lemma cells_dropA : forall (m : mem) A cs k o l, rw_cells psegs m A cs -> skipn k cs = l ->
  Z.of_nat (cells_size (firstn k cs)) = o -> rw_cells psegs m (A + o) l.
Proof.
  intros m A cs k o l H E O. rewrite <- (firstn_skipn k cs) in H.
  apply (proj1 (rw_cells_app psegs m A (firstn k cs) (skipn k cs))) in H as [_ H]. rewrite E, O in H. exact H.
Qed.

Lemma cell_nthA : forall (m : mem) A cs k o c post, rw_cells psegs m A cs -> skipn k cs = c :: post ->
  Z.of_nat (cells_size (firstn k cs)) = o -> rw_cells psegs m (A + o) [c].
Proof.
  intros m A cs k o c post H E O. pose proof (cells_dropA m A cs k o (c :: post) H E O) as D.
  change (c :: post) with ([c] ++ post) in D. exact (proj1 (proj1 (rw_cells_app psegs m (A + o) [c] post) D)).
Qed.

(** the struct's cell lists cover its 5968 bytes (vm_compute once, never cbn at a site: U's di_s4_size) *)
Lemma adi_s1_sizeA : forall b pv wr wb9 ml, Z.of_nat (cells_size (A_diStmt.adi_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s2_sizeA : forall b pv wr wb9 ml W, Z.of_nat (cells_size (A_diStmt.adi_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s3_sizeA : forall b pv wr wb9 ml W P, Z.of_nat (cells_size (A_diStmt.adi_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s4_sizeA : forall b pv wr wb9 ml W P H, Z.of_nat (cells_size (A_diStmt.adi_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

Lemma cells_takeA : forall (m : mem) A cs k l, rw_cells psegs m A cs -> firstn k cs = l -> rw_cells psegs m A l.
Proof.
  intros m A cs k l H E. rewrite <- (firstn_skipn k cs) in H.
  apply (proj1 (rw_cells_app psegs m A (firstn k cs) (skipn k cs))) in H as [H _]. rewrite E in H. exact H.
Qed.

Section PresZ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (**          's cells and errno's across a heap call that keeps the client view (                          ) *)
  Lemma aefE_presZ : forall LB SP (m m' : mem) d, aefE m d -> hook_ciZ CI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' -> aefE m' d.
  Proof.
    intros LB SP m m' d (A & errv & E) (H1 & (iv & IN & I1 & I2)) PR.
    split; [exact (ZdInitOkA2.aef_cells_presO AI LB SP m m' d A H1 PR)|].
    exists errv. pose proof E as [_ (W0 & W1 & _)].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [exact E|].
    intros x R. cbn [cells_size csize] in R. change (Z.of_nat 4) with 4 in R.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.RTlsA.RERRNO_A in *.
    assert (CX : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI x) by (exists iv; split; [exact IN| lia]).
    exact (proj1 (PR x ltac:(lia) (or_intror (or_introl CX)))).
  Qed.
End PresZ.
