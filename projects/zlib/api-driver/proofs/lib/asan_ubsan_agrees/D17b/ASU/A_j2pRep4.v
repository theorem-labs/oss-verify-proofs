From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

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
  Proof using U usp. unfold L, ABase.al_space_beg, jL. cbn [ABase.al_V]. rewrite jV_221, jV_222. ring. Qed.

  Lemma j_rinfo_zero : forall k len, 0 <= k -> 0 <= len -> k + len <= 4096 ->
    rw_cells asegs m (ABase.al_space_beg L + K_SPACE_SIZE + k) [CB (Z.to_nat len) (zeros len)].
  Proof using J U usp.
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
  Proof using . intros A A' cs H <-. exact H. Qed.

  Ltac jri k n :=
    apply (rw_cells_recast asegs m _ [CB (Z.to_nat n) (zeros n)]);
    [ eapply rw_cells_at; [apply (j_rinfo_zero k n); lia|];
      rewrite j_space; unfold L, ABase.al_space_beg, jL, K_SPACE_SIZE, ARep.ARI_STRIDE;
      cbn [ABase.al_V]; rewrite ?jV_221, ?jV_222; ring
    | cbn; repeat split; exact I | reflexivity | reflexivity ].

  Lemma j_aregion_cells : forall c, 1 <= c < K_NUM_CLASSES -> ARep.aregion_cells L (jst L) m c.
  Proof using J U usp.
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

  Lemma j_v208 : 4295491576 <= V 208%nat <= 34326181871 /\ 0 <= V 209%nat <= 15.
  Proof using J usp.
    pose proof (pfact_find V _ (PVar 208 4295491576 34326181871) (j_pfc en inp w V m mo J)
                  ltac:(vm_compute; reflexivity)) as P1.
    pose proof (pfact_find V _ (PVar 209 0 15) (j_pfc en inp w V m mo J) ltac:(vm_compute; reflexivity)) as P2.
    cbn [pfact_ok] in P1, P2. lia.
  Qed.

  Lemma j_space_rng : 17592186044416 <= ABase.al_space_beg L /\ ABase.al_space_beg L + 137439023104 <= 2 ^ 47.
  Proof using J U usp. rewrite j_space. pose proof j_v208 as (A & B). lia. Qed.

  Ltac jempty := apply rw_cells_nil0; [reflexivity|];
    pose proof j_space_rng as (SR1 & SR2); unfold ARep.afreearr, ARep.aregion, ARep.aslot_addr, shad, shlen, ASHOFF,
      K_FREEARR_OFF, K_REGION in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; change (2 ^ 32) with 4294967296;
      Z.div_mod_to_equations; lia.

  Lemma j_afreearray : forall c, 1 <= c < K_NUM_CLASSES -> ARep.afreearray L (jst L) jX m c.
  Proof using J U usp.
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
  Proof using J U usp.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.aslots, ARep.ndist, get_cls, jst, ainit. cbn [a_cls].
    rewrite lookup_empty. cbn [default aclass0 c_allocated_user c_mapped_user]. split.
    - intros k Hk. exfalso. rewrite Zdiv.Zdiv_0_l in Hk. lia.
    - exists []. change (Z.to_nat (0 - 0)) with 0%nat. jempty.
  Qed.

  Lemma j_aslot_shadow : forall c, 1 <= c < K_NUM_CLASSES -> ARep.aslot_shadow L (jst L) jX m c.
  Proof using J U usp.
    intros c Hc. unfold K_NUM_CLASSES in Hc.
    unfold ARep.aslot_shadow, ARep.ndist, ARep.fill_at, get_cls, jst, ainit. cbn [a_cls].
    rewrite lookup_empty. cbn [default aclass0 c_allocated_user c_mapped_user]. split.
    - intros k Hk. exfalso. rewrite Zdiv.Zdiv_0_l in Hk. lia.
    - change (Z.to_nat (shlen (0 - 0))) with 0%nat. jempty.
  Qed.

  Lemma j_arep_rt2 : ARep.arep_rt2 m.
  Proof using J.
    unfold ARep.arep_rt2. repeat (match goal with |- _ /\ _ => split end).
    all: jauto en inp w V m mo J.
  Qed.

  Lemma j_arep_rt3 : ARep.arep_rt3 m.
  Proof using J.
    unfold ARep.arep_rt3. repeat (match goal with |- _ /\ _ => split end).
    all: lazymatch goal with
         | |- exists cb : list byte, rw_cells _ _ _ [CB 8 cb] =>

             exists (cells_bytes [C8 (Z_to_bv 64 (V 45%nat))]);
             apply (rw_cells_recast asegs m _ [C8 (Z_to_bv 64 (V 45%nat))]);
             [ exact (A_j2pExit.j_guard en inp w V m mo J) | cbn; repeat split; exact I | reflexivity | reflexivity ]
         | |- rw_cells _ _ _ [CB 1024 _] => exact (A_j2pShd.j_relro_sh en inp w V m mo J)
         | |- _ => jauto en inp w V m mo J
         end.
  Qed.
End JR4.
