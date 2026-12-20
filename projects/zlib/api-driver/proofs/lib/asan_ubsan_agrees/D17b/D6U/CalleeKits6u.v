                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6Memcpy. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerIface.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require CombinedU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u DeflBlkApi6u Defl6uApi.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem memcpy_run6u_ok : memcpy_run6u.
Proof.
  unfold memcpy_run6u. intros mem regs dst src n bs ra Hrd Hd0 Hd1 Hs0 Hs1 Hdisj Hmap Hret H1 H10 H11 H12.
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
  destruct (ref_memcpy mem (zw dst) (zw src) (Z.of_nat n) bs s6u_rom HOK regs ra Hret H1 H10 H11 H12) as (regs' & Hms & Hk).
  exists regs'. split; [|split].
  - replace (zw A6U_MEMCPY) with ((waddr! AddrU.f_memcpy) : word) by (apply bv_eq; reflexivity). exact Hms.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs' 10 eq_refl), <- H10. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_kept memcpy_clob regs regs' Hk). vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*         (E14,           ,             's          ): DU/Ck's whole read-only window (Callee6u.crc_ro6u's), which
   contains adler32's 8 bytes (U6AdlerBase.img_ok) and the crc tables crc32 reads *)
Definition ROM6u : (word -> option byte) -> Prop :=
  fun m => forall i, (AddrU.a_adler32_combine_1 <= i < AddrU.a_inflate_1)%Z -> m (Z_to_bv 64 i) = None.

Lemma ROM6u_img_ok : forall m, ROM6u m -> U6AdlerBase.img_ok m.
Proof. intros m H i Hi. apply H. unfold U6AdlerBase.RO_LO, U6AdlerBase.RO_HI in Hi. lia. Qed.

Lemma ROM6u_crc : forall m, ROM6u m -> crc_ro6u m.
Proof. intros m H x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply H. exact Hx. Qed.

Lemma rom_local6u_ok : rom_local6u ROM6u.
Proof.
  split; [| exact ROM6u_crc].
  intros m m' Hm Hag i Hi. unfold ROM6u, IMG6U_LO, IMG6U_HI in *.
  rewrite Hag; [apply Hm; exact Hi|]. change (Z_to_bv 64 i) with (zw i). rewrite u_zw_small by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem adler32_run6u_ok : adler32_run6u ROM6u.
Proof.
  unfold adler32_run6u.
  intros mem regs adler P d usp ra Hrd Ha Hcan HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold ADLER_FR6U in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  (* [comment removed for export] *)
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn USEGS mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at USEGS mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw, s6u_segs, DUImg.psegs in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
  (* [comment removed for export] *)
  destruct (Contracts.Adler.CombinedU.call regs mem s6u_rom ra usp adler P len len H1 Hret H2 H10 H11 H12
              ltac:(lia) ltac:(apply Z.mod_small; lia) Ha HP ltac:(lia) ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia])
              Hbelow (ROM6u_img_ok _ HROM) Hrd1)
    as (r & m' & Hms & Hv & Hk & Hfm & Unchanged).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6U_ADLER32) with ((waddr! AddrU.f_adler32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr r 10 = Z_to_bv 64
        (adler32_z_model adler (bytes_at USEGS mem P (Z.to_nat len)))) in Hv.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. subst len. rewrite Nat2Z.id, <- Hmap'.
    change (map (fun b : byte => bv_unsigned b) d) with (bZ d).
    rewrite (adler_models_agree adler P d) by first [assumption | lia]. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply Unchanged. cbn in Hx |- *. lia.
  - exact (proj2 Hfm).
Qed.

(* [comment removed for export] *)
Theorem adler32_null_run6u_ok : adler32_null_run6u.
Proof.
  unfold adler32_null_run6u.
  intros mem regs usp ra Husp1 Husp2 Hmap Hret H1 H2 H11 H12.
  unfold ADLER_FR6U in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  destruct (D17b.U6Adler.u6_adler32_null regs mem s6u_rom ra usp H1 Hret H2 H11 H12 ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia]))
    as (r & m' & Hms & Hv & Hk & Hfm).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6U_ADLER32) with ((waddr! AddrU.f_adler32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. change (Z_to_bv 64 (usp - 128)) with (zw (usp - 128)). rewrite u_zw_small by lia. cbn in Hx. lia.
  - exact (proj2 Hfm).
Qed.
End FXG.
