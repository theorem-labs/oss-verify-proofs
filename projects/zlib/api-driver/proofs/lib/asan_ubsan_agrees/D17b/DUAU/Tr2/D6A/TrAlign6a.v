(*                      (                  helper line;                          ): D17b/DUAU/Tr2/D6A/TrAlign6a.v, the AU port by the 11-15 Both route: the Both text D17b/Both/D6A/TrAlign6a.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 011f550bc583ec33818f57117e3ba149 *)
(*                    (ASan deflate kit): _tr_align on the dsl ASan image, proving TrAlignApi6a.tr_align_run6aF.
   D6U/TrAlign6u's walk, re-run on the ASan code (AddrAU.f__tr_align, 1180 bytes): send_bits(STATIC_TREES << 1, 3),
   send_code(END_BLOCK, static_ltree) (code 0, length 7: the compiler folds the code) and bi_flush, all inlined, in a
   16-byte frame that saves ra; every load and store of the state and the pending buffer is behind a shadow check whose
   byte is 0 over shz0 (ShadowSym.sh_rd), as TrSmall6a. The walk runs in the footprint form (E1/SymEx2F's symexF):
   each access is placed in one of the caller's rng facts by symexF_acc_hook0 below. Four paths, by bi_valid: <= 5
   (both sends keep, bi_flush puts a byte), 6 (both keep, bi_flush puts a short), 7 - 13 (the 7 bits flush, bi_flush
   puts nothing), >= 14 (the 3 bits flush, bi_flush puts a byte). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrAlignApi6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** * The model (TrAlign6u's lemmas) *)

Lemma tr_align_eqA : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code.
  assert (E1 : arr_get static_ltree_fc END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : arr_get static_ltree_dl END_BLOCK = 7) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma sb_nb_0A : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. rewrite Z.shiftl_0_l, Z.lor_0_r. rewrite wrap16_mod', Z.mod_small by lia. reflexivity.
Qed.

Lemma div_mod_byte1A : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eqA : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. intros e nb E. rewrite div_mod_byte1A. apply byte1_eq. exact E. Qed.

(* the 3 bits' carry when they flush: 2 >> (16 - bi_valid) *)
Lemma srl2_valA : forall b, 14 <= b <= 16 -> Z.shiftr (wrap16 2) (Buf_size - b) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma srl2_eqA : forall b, 14 <= b <= 16 -> zaluw ALU_SRL 2 (0 - b + 16) mod 2 ^ 16 = Z.shiftr (wrap16 2) (Buf_size - b).
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma arr_set_congrT : forall (A A' : arr) (i i' v v' : Z), A = A' -> i = i' -> v = v' -> arr_set A i v = arr_set A' i' v'.
Proof. intros; subst; reflexivity. Qed.

(** * The footprint facts, in the forms the walk's addresses take (TrStored6a's) *)

Lemma shz_rng_divA : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

End FXG.
