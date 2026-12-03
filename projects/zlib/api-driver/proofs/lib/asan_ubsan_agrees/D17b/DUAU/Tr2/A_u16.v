(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/A_u16.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/A_u16.v (            unreplayed edition, md5
   980562f7847f632329b68879a02f9829) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* DU NAMES (                   /       ): the       DU texts this file uses, image-free names only (value functions,
   Props over values, pure list lemmas; none carries a DU address or a DU walk): H_u16 {u16_pc, u16_val}. *)
(* RETARGET r1 (           ,                    +              ): A_SHVAR 11-15 literal -> AddrAU.d___asan_shadow_memory_dynamic_address (by symbol); A_SHGOT (its .got slot) -> (addr! (AddrAU.sec_got_lo + 0x60)), the one AU .got slot holding that address (                            ). *)
(* RETARGET r1 G2 (                  ): dsl_u16 is INLINED in the r2 AU pin (no f_dsl_u16): Definition A_DSL_U16
   dropped; nothing in the AU kits names it. *)
(*                             (      ): over                                                         3 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* reloc14 09a85f1409fe1666dd2adfec2a0b44d8 *)
(*           (ASan spike, NOT a deliverable): dsl_u16 on the set-16 dsl ASan image in Part D's walk style
   (Lib.Walk evt / zstep, DslSpec.VmCells), to measure what ASan's inline shadow checks cost a Part D walk.
   The shadow facts are bytes_at (u8ro) facts, so the store tactic carries them; shadow addresses are rewritten to
   their aligned base plus a literal granule offset before the load, and symbolic-index shadow reads get an explicit
   read fact from u8ro_read, as Part D's walks do for payload bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*             RETARGET r1: addr! for the AU .got slot *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_SHVAR : Z := AddrAU.d___asan_shadow_memory_dynamic_address.      (* __asan_shadow_memory_dynamic_address *)
Definition A_SHGOT : Z := (addr! (AddrAU.sec_got_lo + 0x60)).      (* its GOT slot *)

Lemma shr3_add : forall x k, x mod 8 = 0 -> 0 <= x -> 0 <= k -> Z.shiftr (x + 8 * k) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k Hm Hx Hk. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z.mul_comm, Z.div_add by lia. reflexivity.
Qed.

Lemma shr3_16 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 16) 3 = Z.shiftr x 3 + 2.
Proof. intros x Hm Hx. exact (shr3_add x 2 Hm Hx ltac:(lia)). Qed.
Lemma shr3_32 : forall x, x mod 8 = 0 -> 0 <= x -> Z.shiftr (x + 32) 3 = Z.shiftr x 3 + 4.
Proof. intros x Hm Hx. exact (shr3_add x 4 Hm Hx ltac:(lia)). Qed.

Lemma shr3_mono : forall a b, 0 <= a -> a <= b -> Z.shiftr a 3 <= Z.shiftr b 3.
Proof. intros a b Ha Hab. rewrite !Z.shiftr_div_pow2 by lia. apply Z.div_le_mono; lia. Qed.

Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

(* an explicit read fact for the shadow byte at granule offset k of a zero-shadow region H (u8ro base zeros) *)
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Definition dsl_u16_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (u16_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ VAT psegs m' vA (set_pc v (u16_pc v payload)).

(* b1: `A_u16_spec` (125 lines) is OMITTED in the both twin:             's        2 of             the both dsl_u16 (64 bytes) calls dsl_u8 twice, its contract is seat b6's (                  ); no text of the      list cites this statement (              ) *)
