(*                      (               , the dsl_ser_bytes part;            's assignment           and YES          ; api r2
           , ASAN+UBSAN pin             82286177, lps         ):                               , the AU twin of the 11-15 Both text
   below, by the shared                (                               +                , then                +                ).
   BYTECMP (                   , api-driver.asan-ubsan vs                          ): dsl_ser_bytes@dsl.c EQUAL 80/80, so the
   11-15 symbol + offset facts about it carry over unchanged. RETARGET r1: none (retarget_r5's .rt identical to the port).
   Every import is placed in       or is a sibling of this group (no PROVISIONAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  2 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        (                ; seat S5 of             , lent to             's Both/ layer),           , EDITION e1:
   the NON-WALK part of the both twin of                      (ASan template md5         ;        's text) under the
   split by name. The template's ser_cellsA, nshz_valB, cap_ctr_landA, shr_off and ser_cells_conv0A_K are kept WORD
   FOR WORD (their statements name no image address; other texts cite them). NOT MADE: A_SER_BLOOP and ser_loopA (the
   inline FNV loop of the ASan image; on the both image the bytes case CALLS dsl_ser_bytes, whose contract and loop
   are Both/DUA/Sp/A_serbytesF.v + A_serbytesFW.v). NEW: ser_cellsF_A. The walk is in A_serBytesAW.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serbytesF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** what the loop leaves in S over an abstract accepted prefix [acc] (H_serbytes.ser_loop_post's cells): every byte
    taken, or the cap reached after j bytes with the flag set *)
Definition ser_cellsA (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) : Prop :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + n <= 4194304
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (acc ++ bz))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + n)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz tr)])
  \/ (exists j, 0 <= j < n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + j = 4194304
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (acc ++ firstn (Z.to_nat j) bz))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + j)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 1)]).

(** the shadow length (A_stgFA.nshz_valS, restated) *)
Lemma nshz_valB : forall P len, 0 <= P -> 0 < len -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

(** the cap counter as the walk leaves it (H_serbytes.cap_ctr_bv with srli / and's masks) *)
Lemma cap_ctr_landA : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.shiftr c 22) + -1) 18446744073709551615)
                     (Z.land (c + -4194304) 18446744073709551615)) = Z_to_bv 64 (c - 4194304).
Proof.
  intros c Hc. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_serbytes.cap_ctr_bv c Hc). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. reflexivity.
Qed.

(** the shadow address of an 8-aligned base plus 8 k *)
Lemma shr_off : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB = Z.shiftr S 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.

(** the cells for a whole stream [bz] from the zero state (ArmStmtA.S_cellsNA's), over an abstract cap [K] (never
    computed: 4194304 in unary is the stepping tactics' trap) *)
Lemma ser_cells_conv0A_K : forall (K : nat) (m' : mem) (A : Z) (bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> ser_cellsA m' A [] 0 bz n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (firstn K bz))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (firstn K bz)));
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bz <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A bz n EK LEN [(ROOM & SC)|(j & Hj & CAP & SC)]; cbn [app] in SC.
  - change (zlength (@nil Z)) with 0 in ROOM, SC.
    rewrite firstn_all2 by lia.
    replace (zlength bz <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength; lia).
    replace (zlength bz) with (0 + n) by (unfold zlength; lia). exact SC.
  - change (zlength (@nil Z)) with 0 in CAP, SC.
    replace K with (Z.to_nat j) by lia.
    replace (zlength bz <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength; lia).
    replace (zlength (firstn (Z.to_nat j) bz)) with (0 + j) by (unfold zlength; rewrite length_firstn; lia). exact SC.
Qed.

(** NEW (      ): the cells dsl_ser_bytes' contract leaves (A_serbytesF.ser_cellsF) are ser_cellsA's: the two
    definitions have the same body *)
Lemma ser_cellsF_A : forall (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m S acc tr bz n -> ser_cellsA m S acc tr bz n.
Proof. intros m S acc tr bz n H. exact H. Qed.
