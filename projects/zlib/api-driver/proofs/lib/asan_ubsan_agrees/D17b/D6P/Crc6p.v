(*         (Part D, unit E, E14b P side,           ): crc32 as a deflate()-side callee on the dsl plain image, for wrap 2:
   the P twin of            deflate()'s gzip header calls crc32(0, NULL, 0), and read_buf at wrap 2 calls
   crc32(strm->adler, buf, len). The contracts take the D6P callee shape (Callee6p.adler32_run6p); the proofs are DP/Ck's
   crc32 walks (CkLibP.ck_libP: ck_crc32_null, ck_crc32, with mmap-port's C1 twin of      ), with the value in the
   model's crc32_upd (Common/CkZAgree.crc32_z_agree). crc32_z's frame on plain is 80 bytes (CkStmtDP.DP_CRC_FR). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* crc32_z's frame (DP/Ck: DP_CRC_FR) *)
Definition CRC_FR6P : Z := 80.

(* crc32(c, NULL, len) = 0 *)
Definition crc32_null_run6p : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    CRC_FR6P <= usp -> usp < 2 ^ 63 -> mapped mem (usp - CRC_FR6P) CRC_FR6P ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 ->
    exists regs' mem',
      msteps DPImg.psegs (mkst regs (zw A6P_CRC32) mem s6p_rom) (mkst regs' ra mem' s6p_rom)
      /\ reg_get regs' 10 = zw 0
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - CRC_FR6P, CRC_FR6P)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).

(* crc32(crc, P, len) over the bytes d at P, apart from crc32_z's frame (either side,             's ruling C1) *)
Definition crc32_run6p (ROM : (word -> option byte) -> Prop) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn DPImg.psegs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> P + Z.of_nat (length d) < 2 ^ 64 -> Z.of_nat (length d) < 2 ^ 32 ->
    CRC_FR6P <= usp -> usp < 2 ^ 63 -> mapped mem (usp - CRC_FR6P) CRC_FR6P ->
    (1 <= Z.of_nat (length d) -> P + Z.of_nat (length d) <= usp - CRC_FR6P \/ usp <= P) ->
    ROM mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps DPImg.psegs (mkst regs (zw A6P_CRC32) mem s6p_rom) (mkst regs' ra mem' s6p_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - CRC_FR6P, CRC_FR6P)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).

Lemma bytes_of_bZ : forall d : list byte, bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold bytes. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Theorem crc32_null_run6p_ok : crc32_null_run6p.
Proof.
  unfold crc32_null_run6p.
  intros mem regs usp ra Husp1 Husp2 Hmap Hret H1 H2 H11.
  unfold CRC_FR6P in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  destruct (@CkStmtDP.ck_crc32_null fx (@CkLibP.ck_libP fx) regs mem s6p_rom ra usp H1 Hret H2 H11 ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia]))
    as (r & m' & Hms & Hv & Hk & Hfm).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6P_CRC32) with ((waddr! AddrP.f_crc32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. change (Z_to_bv 64 (usp - 80)) with (zw (usp - 80)). rewrite u_zw_small by lia. cbn in Hx. lia.
  - exact (proj2 Hfm).
Qed.

(* crc32_z reads the crc table through the overlay, so the caller's ROM predicate must keep DP/Ck's read-only window
   (a_adler32_combine_1 .. a_inflate_1) pristine. *)
Theorem crc32_run6p_ok : forall ROM : (word -> option byte) -> Prop,
  (forall m, ROM m -> CkStmtDP.img_okDP m) -> crc32_run6p ROM.
Proof.
  intros ROM HRI. unfold crc32_run6p.
  intros mem regs crc P d usp ra Hrd Hc HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold CRC_FR6P in *.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn DPImg.psegs mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at DPImg.psegs mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
  destruct (@CkStmtDP.ck_crc32 fx (@CkLibP.ck_libP fx) regs mem s6p_rom ra usp crc P len len H1 Hret H2 H10 H11 H12
              ltac:(lia) ltac:(apply Z.mod_small; lia) Hc HP ltac:(lia) ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia])
              Hbelow (HRI mem HROM) Hrd1)
    as (r & m' & Hms & Hv & Hk & Hfm).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6P_CRC32) with ((waddr! AddrP.f_crc32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - unfold DPImg.psegs in Hmap'.
    rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. subst len. rewrite Nat2Z.id, <- Hmap'.
    rewrite (CkZAgree.crc32_z_agree P crc _ (bytes_of_bZ d)). reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. change (Z_to_bv 64 (usp - 80)) with (zw (usp - 80)). rewrite u_zw_small by lia. cbn in Hx. lia.
  - exact (proj2 Hfm).
Qed.

(* the form D6P's read_buf walk uses: the window from the ROM predicate's rom_local6p (its last conjunct,          ) *)
Theorem crc32_run6p_rl : forall ROM : (word -> option byte) -> Prop, rom_local6p ROM -> crc32_run6p ROM.
Proof.
  intros ROM HRL. apply crc32_run6p_ok. intros m Hm i Hi. apply (proj2 HRL m Hm).
  unfold CkStmtDP.DP_RO_LO, CkStmtDP.DP_RO_HI in Hi.
  change (bv_unsigned (Z_to_bv 64 i)) with (bv_unsigned (zw i)). rewrite u_zw_small by lia. exact Hi.
Qed.

End FXG.

(* LIA FIREWALL (       , E14b,           ;             's              ).  This file loads LiaFast (through DP/Ck's
   CkLibP), and LiaFast's [Ltac lia ::= lia_fast] applies on Require, not only on Import.  Without the redefinition below,
   every file that loads Crc6p would run lia_fast instead of the D6P chain's [lia], which is Lib/LiaTuning's (Print Ltac
   after the Require blocks of Defl6p_5g, Defl6p_E8M, Defl6p_calls, Defl6w_2p and DeflStored6p_C in an env14 twin:
   LiaTuning).  So restore LiaTuning's body (Lib/LiaTuning.v:544) for every file that loads this one, as D6U/Crc6u does.
   It comes last, so Crc6p's own proofs are unchanged. *)
From Stdlib Require PreOmega.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require LiaTuning.
Ltac lia ::=
  first [ LiaTuning.zify_prune_relevant; LiaTuning.zify_noeuclid_nosat;
          PreOmega.Z.euclidean_division_equations_cleanup; xlia zchecker
        | LiaTuning.zify_prune; LiaTuning.zify_noeuclid; PreOmega.Z.euclidean_division_equations_cleanup; xlia zchecker
        | LiaTuning.zify_prune; Zify.zify; xlia zchecker
        | Zify.zify; xlia zchecker ].
