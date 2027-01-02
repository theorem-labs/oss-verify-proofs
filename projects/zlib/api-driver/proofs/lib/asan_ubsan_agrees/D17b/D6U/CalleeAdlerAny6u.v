(* pc-inflate            (F2, ruled by                     /       ): adler32's callee contract WITHOUT adler_canon, for
   inflate's check. A non-canonical check is reachable (FDICT's dictid survives inflateSync, inflateValidate(1) turns
   checking back on), and adler32_run6u (Callee6u) takes adler_canon. The binary walk underneath (U6Adler.u6_adler32)
   needs no canon; its result is cks' adler32_z_model, the C's own structure, which equals the byte-exact model
   InflateState.iadler32_upd for every adler value (adler32_z_model_exact below). adler32_run6u stays for deflate. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6Memcpy. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerIface.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require CombinedU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflAdlerCk.
(* D6S/CalleeKits6 for its image-free kit (getr_nz, frame_of_keeps), exactly as CalleeKits6u imports it;        's efl
   cut re-points both to the image-free split (told by file,           ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ======================================================================== *)
(** ** the contract *)
(* ======================================================================== *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the statement lives in CalleeAny6u (light imports, for the walks) *)
Theorem adler32_any_run6u_ok : adler32_any_run6u ROM6u.
Proof.
  unfold adler32_any_run6u.
  intros mem regs adler P d usp ra Hrd Ha HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold ADLER_FR6U in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn USEGS mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at USEGS mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw, s6u_segs, DUImg.psegs in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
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
    rewrite (adler32_z_model_exact adler (bZ d)) by first [lia | apply bZ_range]. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply Unchanged. cbn in Hx |- *. lia.
  - exact (proj2 Hfm).
Qed.
End FXG.
