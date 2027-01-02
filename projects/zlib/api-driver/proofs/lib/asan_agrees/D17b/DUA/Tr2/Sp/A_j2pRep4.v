(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                         md5               *)
(*            (J2-P,           ): the heap representation at main's entry, part 4: the 31 size classes, all empty at
   the initial state (get_cls = aclass0, ndist = 0): their region-info rows are the zero page the start-up mapped at
   space_beg + 2^37 (MZeroC, 4096 bytes); the free arrays, slots and slot shadows are empty ranges. And arep_rt2 /
   arep_rt3 (literal cells). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd A_j2pImg A_j2pKb A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pRep1 A_j2pFldC A_j2pRep2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

(** an empty cell list's range *)
Lemma rw_cells_nil0 : forall segs (m : mem) A bs, bs = [] -> 0 <= A <= 2 ^ 64 -> rw_cells segs m A [CB 0 bs].
Proof.
  intros segs m A bs -> H. change (2 ^ 64) with 18446744073709551616 in H.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - unfold bytes_at. cbn. change (2 ^ 64) with 18446744073709551616.
    split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
  - unfold wr_at. cbn. change (2 ^ 64) with 18446744073709551616.
    split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
Qed.

Section JR4.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Variable U : list (list Z).
  Let usp := bv_unsigned (en_sp en).
  Let L := jL usp V U.

  Lemma j_space : ABase.al_space_beg L = 4096 * V 208%nat + -4096 * V 209%nat + 65536.
  Proof. unfold L, ABase.al_space_beg, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb]. ring. Qed.

  (** the region-info page at space_beg + 2^37: zero *)
  Lemma j_rinfo_zero : forall k len, 0 <= k -> 0 <= len -> k + len <= 4096 ->
    rw_cells asegs m (ABase.al_space_beg L + K_SPACE_SIZE + k) [CB (Z.to_nat len) (zeros len)].
  Proof.
    intros k len H1 H2 H3.
    pose proof (j_find en inp w V m mo J
                  (MZeroC (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008))
                          4096) ltac:(vm_compute; reflexivity)) as Z0.
    cbn [mfact_ok zv] in Z0.
    pose proof (rw_zeros_sub asegs m _ 4096 k len Z0 H1 H2 H3) as Z1.
    rewrite j_space. unfold K_SPACE_SIZE. change (2 ^ 37) with 137438953472.
    replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 137438953472 + k)
      with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008 + k) by ring.
    exact Z1.
  Qed.

  Lemma rw_cells_at : forall (A A' : Z) cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
  Proof. intros A A' cs H <-. exact H. Qed.

  (* a row's cells at the region-info page, any address form *)
  Ltac jri k n :=
    apply (rw_cells_recast asegs m _ [CB (Z.to_nat n) (zeros n)]);
    [ eapply rw_cells_at; [apply (j_rinfo_zero k n); lia|];
      rewrite j_space; unfold L, ABase.al_space_beg, jL, K_SPACE_SIZE, ARep.ARI_STRIDE;
      cbn [ABase.al_V]; unfold jV; cbn [Nat.eqb]; ring
    | cbn; repeat split; exact I | reflexivity | reflexivity ].

  Lemma j_aregion_cells : forall c, 1 <= c < K_NUM_CLASSES -> ARep.aregion_cells L (jst L) m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.aregion_cells, ARep.aregion_info, get_cls, jst, ainit. cbn [a_cls].
    rewrite lookup_empty. cbn [default aclass0 c_num_freed c_mapped_free_array c_allocated_user c_mapped_user].
    repeat (match goal with |- _ /\ _ => split end).
    - jri (c * 128) 16.
    - jri (c * 128 + 16) 48.
    - exists (zeros 4). change (Z.to_nat 4) with (Z.to_nat 4). jri (c * 128 + 64) 4.
    - jri (c * 128 + 68) 1.
    - exists (zeros 56). jri (c * 128 + 72) 56.
  Qed.

  (** the reserved space: V 208's range, V 209 = its 64 KiB misalignment in pages *)
  Lemma j_v208 : 4295491576 <= V 208%nat <= 34326181871 /\ 0 <= V 209%nat <= 15.
  Proof.
    pose proof (pfact_find V _ (PVar 208 4295491576 34326181871) (j_pfc en inp w V m mo J)
                  ltac:(vm_compute; reflexivity)) as P1.
    pose proof (pfact_find V _ (PVar 209 0 15) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P2.
    cbn [pfact_ok] in P1, P2. lia.
  Qed.

  Lemma j_space_rng : 17592186044416 <= ABase.al_space_beg L /\ ABase.al_space_beg L + 137439023104 <= 2 ^ 47.
  Proof. rewrite j_space. pose proof j_v208 as (A & B). lia. Qed.

  Ltac jempty := apply rw_cells_nil0; [reflexivity|];
    pose proof j_space_rng as (SR1 & SR2); unfold ARep.afreearr, ARep.aregion, ARep.aslot_addr, shad, shlen, ASHOFF,
      K_FREEARR_OFF, K_REGION in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; change (2 ^ 32) with 4294967296;
      Z.div_mod_to_equations; lia.

  Lemma j_afreearray : forall c, 1 <= c < K_NUM_CLASSES -> ARep.afreearray L (jst L) jX m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.afreearray, get_cls, jst, ainit. cbn [a_cls jX ARep.x_cls ARep.xc_free map].
    rewrite lookup_empty. cbn [default aclass0 c_num_freed c_mapped_free_array].
    repeat (match goal with |- _ /\ _ => split end).
    - unfold u32arr. cbn [u32s length Z.of_nat]. split.
      + pose proof j_space_rng as (SR1 & SR2). unfold bytes_at, ARep.afreearr, ARep.aregion, K_FREEARR_OFF, K_REGION.
        change (2 ^ 32) with 4294967296. cbn [length Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. exfalso. cbn in Hi. lia.
      + pose proof j_space_rng as (SR1 & SR2). unfold wr_at, ARep.afreearr, ARep.aregion, K_FREEARR_OFF, K_REGION.
        change (2 ^ 32) with 4294967296. split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
    - exists []. change (Z.to_nat (0 - 4 * 0)) with 0%nat. jempty.
    - exists []. change (Z.to_nat (shlen 0)) with 0%nat. jempty.
  Qed.

  Lemma j_aslots : forall c, 1 <= c < K_NUM_CLASSES -> ARep.aslots L (jst L) jX m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.aslots, ARep.ndist, get_cls, jst, ainit. cbn [a_cls].
    rewrite lookup_empty. cbn [default aclass0 c_allocated_user c_mapped_user]. split.
    - intros k Hk. exfalso. rewrite Zdiv.Zdiv_0_l in Hk. lia.
    - exists []. change (Z.to_nat (0 - 0)) with 0%nat. jempty.
  Qed.

  Lemma j_aslot_shadow : forall c, 1 <= c < K_NUM_CLASSES -> ARep.aslot_shadow L (jst L) jX m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.aslot_shadow, ARep.ndist, ARep.fill_at, get_cls, jst, ainit. cbn [a_cls].
    rewrite lookup_empty. cbn [default aclass0 c_allocated_user c_mapped_user]. split.
    - intros k Hk. exfalso. rewrite Zdiv.Zdiv_0_l in Hk. lia.
    - change (Z.to_nat (shlen (0 - 0))) with 0%nat. jempty.
  Qed.

  Lemma j_arep_rt2 : ARep.arep_rt2 m.
  Proof.
    unfold ARep.arep_rt2. repeat (match goal with |- _ /\ _ => split end).
    all: jauto en inp w V m mo J.
  Qed.

  (* one conjunct of arep_rt3 (speed edition: the 19 conjuncts in short sentences, each under ~1 s) *)
  Local Ltac jrt3 :=
    lazymatch goal with
    | |- exists cb : list byte, rw_cells _ _ _ [CB 8 cb] =>
        (* the stack guard (V 45), as the exit file reads it *)
        exists (cells_bytes [C8 (Z_to_bv 64 (V 45%nat))]);
        apply (rw_cells_recast asegs m _ [C8 (Z_to_bv 64 (V 45%nat))]);
        [ exact (A_j2pExit.j_guard en inp w V m mo J) | cbn; repeat split; exact I | reflexivity | reflexivity ]
    | |- _ => jauto en inp w V m mo J
    end.

  Lemma j_arep_rt3 : ARep.arep_rt3 m.
  Proof.
    unfold ARep.arep_rt3. repeat (match goal with |- _ /\ _ => split end).
    1-7: jrt3.
    1-7: jrt3.
    1-4: jrt3.
    exact (A_j2pShd.j_relro_sh en inp w V m mo J).
  Qed.
End JR4.
