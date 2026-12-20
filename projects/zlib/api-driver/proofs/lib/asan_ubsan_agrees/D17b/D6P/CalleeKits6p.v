(*                    (P callee kits,          ): D6P/Callee6p's memcpy_run6p and adler32_run6p discharged on the dsl
   plain image (DPImg.psegs), as D6U/CalleeKits6u does on U: memcpy by the root P6Memcpy walk (U6Memcpy carried by
                    ; memcpy's code is fact-for-fact U6's), adler32 by the root P6Adler walk (S6Adler carried by
                       ; adler32_z is code-equal efl <-> P up to relocation). The image-free helpers (frame_of_keeps,
   getr_nz, adler_models_agree) are D6S/CalleeKits6_free's. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6Memcpy. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerIface.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require CombinedP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
Import ListNotations.
Local Open Scope Z_scope.
(* the zify division flag off for this file's lia (as CalleeKits6u) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* memcpy: P6Memcpy.ref_memcpy at AddrP.f_memcpy, its kept registers turned into Callee6p's frame *)
Theorem memcpy_run6p_ok : memcpy_run6p.
Proof.
  unfold memcpy_run6p. intros mem regs dst src n bs ra Hrd Hd0 Hd1 Hs0 Hs1 Hdisj Hmap Hret H1 H10 H11 H12.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  assert (HOK : mcH mem (zw dst) (zw src) (Z.of_nat n) bs).
  { constructor.
    - lia.
    - rewrite Hlen, Nat2Z.id. reflexivity.
    - rewrite Hlen. exact Hrd.
    - rewrite Hlen. destruct n as [|n']; [reflexivity|].
      apply symex_store_ok; [lia | lia | lia |]. intros x Hx. apply Hmap. lia.
    - rewrite !u_zw_small by lia. lia.
    - rewrite u_zw_small by lia. lia.
    - rewrite u_zw_small by lia. lia. }
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  destruct (ref_memcpy mem (zw dst) (zw src) (Z.of_nat n) bs s6p_rom HOK regs ra Hret H1 H10 H11 H12) as (regs' & Hms & Hk).
  exists regs'. split; [|split].
  - replace (zw A6P_MEMCPY) with ((waddr! AddrP.f_memcpy) : word) by (apply bv_eq; reflexivity). exact Hms.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs' 10 eq_refl), <- H10. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_kept memcpy_clob regs regs' Hk). vm_compute. reflexivity.
Qed.

(* the ROM predicate: Callee6p.crc_ro6p's read-only window [a_adler32_combine_1, a_inflate_1) (       's E14 R1 shape,
   as ROM6u), which contains adler32's 8 magic bytes (P6AdlerBase.img_ok) and the crc tables *)
Definition ROM6p : (word -> option byte) -> Prop :=
  fun m => forall i, (AddrP.a_adler32_combine_1 <= i < AddrP.a_inflate_1)%Z -> m (Z_to_bv 64 i) = None.

Lemma ROM6p_img_ok : forall m, ROM6p m -> P6AdlerBase.img_ok m.
Proof. intros m H i Hi. apply H. unfold P6AdlerBase.RO_LO, P6AdlerBase.RO_HI in Hi. lia. Qed.

Lemma ROM6p_crc : forall m, ROM6p m -> crc_ro6p m.
Proof. intros m H x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply H. exact Hx. Qed.

Lemma rom_local6p_ok : rom_local6p ROM6p.
Proof.
  split; [| exact ROM6p_crc].
  intros m m' Hm Hag i Hi. unfold ROM6p, IMG6P_LO, IMG6P_HI in *.
  rewrite Hag; [apply Hm; exact Hi|]. change (Z_to_bv 64 i) with (zw i). rewrite u_zw_small by lia. lia.
Qed.

(* adler32: P6Adler.p6_adler32 at AddrP.f_adler32 (the wrapper's tail call into adler32_z), its value turned into
   adler32_z_spec by CalleeKits6_free.adler_models_agree *)
Theorem adler32_run6p_ok : adler32_run6p ROM6p.
Proof.
  unfold adler32_run6p.
  intros mem regs adler P d usp ra Hrd Ha Hcan HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold ADLER_FR6p in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  (* the byte-wise reads the walk asks for, from the one read of d *)
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at RSEGS mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw, DPImg.psegs in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
  destruct (Contracts.Adler.CombinedP.call regs mem s6p_rom ra usp adler P len len H1 Hret H2 H10 H11 H12
              ltac:(lia) ltac:(apply Z.mod_small; lia) Ha HP ltac:(lia) ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia])
              Hbelow (ROM6p_img_ok _ HROM) Hrd1)
    as (r & m' & Hms & Hv & Hk & Hfm & Unchanged).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6P_ADLER32) with ((waddr! AddrP.f_adler32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr r 10 = Z_to_bv 64
        (adler32_z_model adler (bytes_at RSEGS mem P (Z.to_nat len)))) in Hv.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. subst len. rewrite Nat2Z.id, <- Hmap'.
    change (map (fun b : byte => bv_unsigned b) d) with (bZ d).
    rewrite (adler_models_agree adler P d) by first [assumption | lia]. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply Unchanged. cbn in Hx |- *. lia.
  - exact (proj2 Hfm).
Qed.
End FXG.
