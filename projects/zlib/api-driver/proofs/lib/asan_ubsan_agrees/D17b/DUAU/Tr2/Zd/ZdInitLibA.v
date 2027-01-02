(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 18 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                    
   (template md5                                 ; rule 4c). Against the template: the Require lines and the whole-path
   names of bound texts re-bound; the Require of ZdInitEndA1 / ZdInitEndA2 is REPLACED by the re-homed definitions text
   Both/DUA/Zd/ZdInitEndDefsA (            's        YES,            this text cites four Definitions of those two and no
   lemma), and the four are written by that text's whole path at every use. The template's head follows. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): the four array grants as options (U's ZdInitLibU /
   ZdInitFailU at ASan's blocks). An outcome is None (denied) or Some (pointer, block address, the body's bytes); its
   table entry [onbA], heap block [onlA], value [ovalA] and deflateEnd slot [oentA]. The five new entries, newest first,
   as the table ([nb5A]) and the heap list ([nl5A]) hold them; their lookups, ids, and removal by deflateEnd's frees. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndDefsA.   (* the template: Require Import ZdInitEndA1 ZdInitEndA2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).

Definition isnoneA (o : og) : bool := match o with None => true | Some _ => false end.
Definition ovalA (o : og) : Z := match o with Some (_, A, _) => A + 32 | None => 0 end.
Definition onlA (o : og) (sz : Z) : list ablk3 := match o with Some (p, A, _) => [(p, A, sz)] | None => [] end.
Definition onbA (o : og) (t sz : Z) : list (N * (aptrA * Z)) :=
  match o with Some (p, _, _) => [(Z.to_N t, (p, sz))] | None => [] end.
Definition oentA (o : og) (t sz : Z) : option (N * ablk3) :=
  match o with Some (p, A, _) => Some (Z.to_N t, (p, A, sz)) | None => None end.
Definition obodyA (m : mem) (o : og) (n : nat) : Prop :=
  match o with Some (_, A, b) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n b] /\ length b = n | None => True end.

(** the five new entries, newest first: pending_buf (tick 4), head (3), prev (2), window (1), the state (0) *)
Definition nb5A (ow op oh ob : og) (n : Z) (p0 : aptrA) (szW szH szB : Z) : list (N * (aptrA * Z)) :=
  onbA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB ++ onbA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH ++ onbA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW
  ++ onbA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW ++ [(Z.to_N n, (p0, 32 + 1 * 5968))].
Definition nl5A (ow op oh ob : og) (p0 : aptrA) (A0 szW szH szB : Z) : list ablk3 :=
  onlA ob szB ++ onlA oh szH ++ onlA op szW ++ onlA ow szW ++ [(p0, A0, 32 + 1 * 5968)].

Lemma tk_valsA : forall n, 0 <= n -> n + 5 < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n = n + 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n = n + 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n = n + 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n = n + 4
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n = n + 5.
Proof.
  intros n H0 H1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1.
  assert (M : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x)
    by (intros x Hx; unfold DslBytes.m32, DslBytes.ones32; change 4294967295 with (Z.ones 32);
        rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (M (n + 1)) by lia. rewrite (M (n + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1)) by lia.
  rewrite (M (n + 1 + 1 + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1 + 1 + 1)) by lia. lia.
Qed.

Lemma oval_entA : forall o t sz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval (oentA o t sz) = ovalA o.
Proof. intros [[[p A] b]|] t sz; reflexivity. Qed.

Lemma oids_entA : forall o t sz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids (oentA o t sz) = map fst (onbA o t sz).
Proof. intros [[[p A] b]|] t sz; reflexivity. Qed.

(** the model's frees (ZdInitModelU.di_log's tail) as deflateEnd's slots free them *)
Lemma frees5A : forall (ow op oh ob : og) n szW szH szB,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (isnoneA ob) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n))
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (isnoneA oh) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n))
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (isnoneA op) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (isnoneA ow) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N n)]
  = map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees (oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB) (oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH)
                   (oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW) (oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW) (Z.to_N n)).
Proof.
  intros ow op oh ob n szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|]; reflexivity.
Qed.

Lemma ofrees_nb5A : forall (ow op oh ob : og) n p0 szW szH szB,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees (oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB) (oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH) (oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW)
         (oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW) (Z.to_N n)
  = map fst (nb5A ow op oh ob n p0 szW szH szB).
Proof.
  intros ow op oh ob n p0 szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|]; reflexivity.
Qed.

Lemma lbl_rel_appA : forall nb nl bl LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA nb nl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (nb ++ bl) (nl ++ LBL).
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL H1 H2; cbn in H1 |- *; try contradiction; [exact H2|].
  destruct H1 as (E1 & E2 & H1). refine (conj E1 (conj E2 _)). exact (IH nl bl LBL H1 H2).
Qed.

Lemma lbl_rel_nb5A0 : forall (ow op oh ob : og) n p0 A0 szW szH szB,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (nb5A ow op oh ob n p0 szW szH szB) (nl5A ow op oh ob p0 A0 szW szH szB).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB.
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|];
    cbn; repeat split.
Qed.

Lemma lbl_rel_nb5A : forall (ow op oh ob : og) n p0 A0 szW szH szB bl LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB bl LBL H. apply lbl_rel_appA; [apply lbl_rel_nb5A0| exact H].
Qed.

(** freeing the front entries, in order, leaves the rest *)
Lemma front_remsA : forall nb nl (bl : list (N * (aptrA * Z))) LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA nb nl ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA (map fst nb) (nb ++ bl) = bl /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (map fst nb) (nb ++ bl) (nl ++ LBL) = LBL.
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL H; cbn in H; try contradiction; [split; reflexivity|].
  destruct H as (_ & _ & H). cbn [map fst bremsA lremsA app].
  unfold bremA. cbn [blk_lookup blk_remove lremA]. rewrite N.eqb_refl. exact (IH nl bl LBL H).
Qed.

(** a lookup past entries with other ids *)
Lemma bmapA_appA : forall nb nl bl LBL i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA nb nl -> ~ In i (map fst nb) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (nb ++ bl) (nl ++ LBL) i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL i.
Proof.
  induction nb as [|[b [p k]] nb IH]; intros [|blk nl] bl LBL i H NI; cbn in H; try contradiction; [reflexivity|].
  destruct H as (_ & _ & H). cbn [map fst In] in NI. cbn [app bmapA].
  destruct (N.eqb_spec b i) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  apply IH; [exact H| intros X; apply NI; right; exact X].
Qed.

(** an optional slot after a prefix of other ids *)
Lemma oslot_midA : forall pre nlpre (o : og) t sz post nlpost, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA pre nlpre -> ~ In (Z.to_N t) (map fst pre) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (pre ++ onbA o t sz ++ post) (nlpre ++ onlA o sz ++ nlpost) (oentA o t sz).
Proof.
  intros pre nlpre [[[p A] b]|] t sz post nlpost H NI; [| exact I].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot oentA]. rewrite (bmapA_appA pre nlpre _ _ _ H NI). cbn [onbA onlA app bmapA]. rewrite N.eqb_refl.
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
  0 <= n -> n + 5 < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl n -> List.NoDup (map fst (nb5A ow op oh ob n p0 szW szH szB ++ bl)).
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
(*          AU speed edit (    ): oslots5A's per-case close, the 11-15 text's words *)
Local Ltac eqbs_closeA :=
  repeat match goal with |- context [N.eqb ?x ?y] =>
    let E := fresh "E" in destruct (N.eqb_spec x y) as [E|E];
      [try (apply Z2N.inj in E; lia)| try (exfalso; apply E; reflexivity)] end;
  repeat split.
Lemma oslots5A : forall (ow op oh ob : og) n p0 A0 szW szH szB bl LBL, 0 <= n -> n + 5 < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (nb5A ow op oh ob n p0 szW szH szB ++ bl) (nl5A ow op oh ob p0 A0 szW szH szB ++ LBL) (Z.to_N n)
     = Some (p0, A0, 32 + 1 * 5968).
Proof.
  intros ow op oh ob n p0 A0 szW szH szB bl LBL N0 N1.
  destruct (tk_valsA n N0 N1) as (T1 & T2 & T3 & T4 & _).
  unfold nb5A, nl5A. rewrite T1, T2, T3, T4.
  (*          AU speed edit (    , proof only): the 11-15 single sentence (2.46 s u on the AU build) split into the
     destruct, the cbn, and the sixteen cases' closes in four sentences of four goals each *)
  destruct ow as [[[pw aw] bw]|], op as [[[pp ap] bp]|], oh as [[[ph ah] bh]|], ob as [[[pb ab] bb]|].
  all: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot oentA onbA onlA app bmapA].
  1-4: eqbs_closeA.
  1-4: eqbs_closeA.
  1-4: eqbs_closeA.
  all: eqbs_closeA.
Qed.

Lemma nul_ofA : forall (ow op oh ob : og), (isnoneA ow || isnoneA op || isnoneA oh || isnoneA ob)%bool = true ->
  ovalA ow = 0 \/ ovalA op = 0 \/ ovalA oh = 0 \/ ovalA ob = 0.
Proof.
  intros [[[? ?] ?]|] [[[? ?] ?]|] [[[? ?] ?]|] [[[? ?] ?]|] H; cbn in H; try discriminate; cbn;
    first [left; reflexivity| right; left; reflexivity| right; right; left; reflexivity| right; right; right; reflexivity].
Qed.

(** the heap blocks of the five *)
Lemma in_nl5A : forall (ow op oh ob : og) p0 A0 szW szH szB,
  In (p0, A0, 32 + 1 * 5968) (nl5A ow op oh ob p0 A0 szW szH szB)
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
Lemma cells_dropA : forall (m : mem) A cs k o l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> skipn k cs = l ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (firstn k cs)) = o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + o) l.
Proof.
  intros m A cs k o l H E O. rewrite <- (firstn_skipn k cs) in H.
  apply (proj1 (rw_cells_app psegs m A (firstn k cs) (skipn k cs))) in H as [_ H]. rewrite E, O in H. exact H.
Qed.

Lemma cell_nthA : forall (m : mem) A cs k o c post, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> skipn k cs = c :: post ->
  Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (firstn k cs)) = o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A + o) [c].
Proof.
  intros m A cs k o c post H E O. pose proof (cells_dropA m A cs k o (c :: post) H E O) as D.
  change (c :: post) with ([c] ++ post) in D. exact (proj1 (proj1 (rw_cells_app psegs m (A + o) [c] post) D)).
Qed.

(** the struct's cell lists cover its 5968 bytes (vm_compute once, never cbn at a site: U's di_s4_size) *)
Lemma adi_s1_sizeA : forall b pv wr wb9 ml, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s1 b pv wr wb9 ml)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s2_sizeA : forall b pv wr wb9 ml W, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s2 b pv wr wb9 ml W)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s3_sizeA : forall b pv wr wb9 ml W P, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s3 b pv wr wb9 ml W P)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.
Lemma adi_s4_sizeA : forall b pv wr wb9 ml W P H, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s4 b pv wr wb9 ml W P H)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

Lemma cells_takeA : forall (m : mem) A cs k l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> firstn k cs = l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A l.
Proof.
  intros m A cs k l H E. rewrite <- (firstn_skipn k cs) in H.
  apply (proj1 (rw_cells_app psegs m A (firstn k cs) (skipn k cs))) in H as [H _]. rewrite E in H. exact H.
Qed.
