(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                    (ASan deflate kit): what D6U's kit took from Callee6u, on the dsl ASan image: the image bounds
   and the ROM predicate's locality. U's rom_local6u also gave crc_ro6u (the crc tables, read through the overlay); on
   ASan the checksum contracts take Lib.Mem.mem_inv instead (AUB21/Ck6aStmt), so rom_local6a gives that, and mem_inv
   is itself such a ROM predicate. The deflate walks' memory band: every region they write lies outside ASan's shadow
   band [SHB, HIGHMEM_LO): each is an amem_rng range (DUA/LayoutA), so no store of theirs reaches a shadow
   byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition IMG6A_LO : Z := AddrAU.img_lo.
Definition IMG6A_HI : Z := AddrAU.img_hi.

Definition rom_local6a (ROM : (word -> option byte) -> Prop) : Prop :=
  (forall m m' : word -> option byte,
    ROM m -> (forall x : word, IMG6A_LO <= bv_unsigned x < IMG6A_HI -> m' x = m x) -> ROM m')
  /\ (forall m, ROM m -> Mem.mem_inv s6a_segs m).

(* a byte outside the image is on no segment, so mem_inv is local to the image *)
Lemma rom_local6a_mem_inv : rom_local6a (Mem.mem_inv s6a_segs).
Proof.
  split; [|intros m H; exact H].
  intros m m' H E a b Ha. pose proof (bv_unsigned_in_range 64 a) as R. change (bv_modulus 64) with (2 ^ 64) in R.
  destruct (Z_lt_dec (bv_unsigned a) IMG6A_LO) as [Lo|Lo];
    [|destruct (Z_lt_dec (bv_unsigned a) IMG6A_HI) as [Hi|Hi]].
  - apply DAUImg.ref_ro_addr_false. unfold IMG6A_LO in Lo. lia.
  - rewrite (E a) in Ha by lia. exact (H a b Ha).
  - apply DAUImg.ref_ro_addr_false. unfold IMG6A_HI in Hi. lia.
Qed.

(** the band: the layer's amem_rng (DUA/LayoutA) *)

(* the shadow byte of any byte below 2^47 lies in the band's gap *)
Lemma shadow_in_gap : forall x, 0 <= x < 2 ^ 47 -> SHB <= shadow_of x < HIGHMEM_LO.
Proof.
  intros x Hx. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

(* so a band region is apart from every shadow range of bytes below 2^47 *)
Lemma band_apart_shadow : forall lo n P len, amem_rng lo n -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  disj_franges [(lo, n)] (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros lo n P len B HP Hl HT x Hx [Hin|[]]. unfold amem_rng in B.
  pose proof (shadow_in_gap P ltac:(lia)) as G0. pose proof (shadow_in_gap (P + len - 1) ltac:(lia)) as G1.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  unfold shadow_of in G0, G1, Hx. rewrite NE in Hx. lia.
Qed.

End FXG.
