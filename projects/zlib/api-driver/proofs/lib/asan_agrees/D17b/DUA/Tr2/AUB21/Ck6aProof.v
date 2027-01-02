(*                          (            ,        row 33): r2 port of         D17b/AUB21/Ck6aProof.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aProof. *)
(*                    (ASan (A), sub 21's checksum family): proofs of AUB21/Ck6aStmt's call contracts, from sub 21's
   kit walks carried to the dsl ASan image (AU21e/CkA), through RegsEqv0 / CkBridgeB2's bridge_postA and CkBridgeC's
   bridge_leafA (the register form) and CkLayerA (the memory facts, both ways). *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Asan.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Asan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RegKeepA.   (*                            /                  , in place of the D6S donor-image kit (same frame_of_keeps, byte for byte) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CkAImg CkAShadow CkAIface AdlA_closed CrcA_z CrcA_comb CrcA_gen CrcA_cop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkBridgeB2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkBridgeC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import CkLayerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.

Section FXG. Context {fx : OP.FPState}.

Notation REGS regs := (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5)
  (reg_get regs 6) (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11)
  (reg_get regs 12) (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
  (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22) (reg_get regs 23)
  (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27) (reg_get regs 28) (reg_get regs 29)
  (reg_get regs 30) (reg_get regs 31)).

(** a kit run to ck_postA with lo = usp - FR is a contract run in the layer's frame form *)
Lemma finish_frame6a : forall (FR : Z) (regs : bvmap 5 word) (pcz : Z) (m : word -> option byte) RNG (res usp : Z)
    (ra : word),
  reg_get regs 1 = ra -> ret_ok ra -> reg_get regs 2 = zw usp ->
  HIGHMEM_LO + FR <= usp -> usp <= 2 ^ 47 -> 0 < FR <= 4096 ->
  stk_shz0 s6a_segs m usp FR ->
  ExecF.evtF AImg.asegs RNG
    (CkAIface.ck_postA FR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
       (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
       (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
       (@OP.fp_regs fx) (@OP.fp_csr fx) res (usp - FR) m)
    (MState.MS (REGS regs) (@OP.fp_regs fx) (Z_to_bv 64 pcz) (@OP.fp_csr fx) None m
       (Lib.PropExec.seg_rom AImg.asegs)) ->
  exists regs' m',
    msteps s6a_segs (mkst regs (zw pcz) m s6a_rom) (mkst regs' ra m' s6a_rom)
    /\ reg_get regs' 10 = zw res /\ reg_get regs' 2 = zw usp
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
    /\ agree_out (stk_out usp FR) m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ Mem.mem_inv s6a_segs m' /\ stk_shz0 s6a_segs m' usp FR.
Proof.
  intros FR regs pcz m RNG res usp ra H1 Hret H2 Hs1 Hs2 HF SZ K. subst ra.
  destruct (bridge_postA FR regs _ m RNG res (usp - FR) Hret K) as (r & m' & RUN & R10 & KC & MU & WM & MI & ST).
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  rewrite SP in MU, ST.
  destruct (regs6a regs r usp res H2 R10 KC) as (E10 & E2 & CL).
  destruct (post6a m m' usp FR Hs1 Hs2 HF MU ST SZ) as (AO & GR & SZ').
  exists r, m'. split; [exact RUN|]. split; [exact E10|]. split; [exact E2|]. split; [exact CL|].
  split; [exact AO|]. split; [exact GR|]. split; [exact MI | exact SZ'].
Qed.

(** a kit run to ck_leaf_postA is a frameless contract run (memory unchanged) *)
Lemma finish_leaf6a : forall (regs : bvmap 5 word) (pcz : Z) (m : word -> option byte) RNG (res : Z) (ra : word),
  reg_get regs 1 = ra -> ret_ok ra ->
  ExecF.evtF AImg.asegs RNG
    (CkAIface.ck_leaf_postA (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
       (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
       (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
       (@OP.fp_regs fx) (@OP.fp_csr fx) res m)
    (MState.MS (REGS regs) (@OP.fp_regs fx) (Z_to_bv 64 pcz) (@OP.fp_csr fx) None m
       (Lib.PropExec.seg_rom AImg.asegs)) ->
  exists regs',
    msteps s6a_segs (mkst regs (zw pcz) m s6a_rom) (mkst regs' ra m s6a_rom)
    /\ reg_get regs' 10 = zw res
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r).
Proof.
  intros regs pcz m RNG res ra H1 Hret K. subst ra.
  destruct (bridge_leafA regs _ m RNG res Hret K) as (r & RUN & R10 & KC).
  exists r. split; [exact RUN|]. split.
  - rewrite getr_nz0 in R10 by reflexivity. exact R10.
  - apply (RegKeepA.frame_of_keeps RefMemcpyLib.callee_saved ck_clob6a regs r KC). vm_compute. reflexivity.
Qed.

Theorem adler32_run6a_ok : adler32_run6a.
Proof.
  unfold adler32_run6a.
  intros mem regs adler P d usp ra Hrd Ha Hcan HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, ADLER_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold ADLER_FR6A in Hbuf'. pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 160) 160 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 160 + 160) with usp in ST by lia.
  pose proof (kit_buf mem P d HP ltac:(lia) Hrd SZB) as CB.
  pose proof (Contracts.Adler.Asan.adler32_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 160) adler P (Z.of_nat (length d))
                (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB H10 Ha H11 HP ltac:(rewrite LB, SP; lia) H12 ltac:(lia)
                ltac:(rewrite LB; apply Z.mod_small; lia) CB) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *) specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 160 regs AddrA.f_adler32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal.
  rewrite (CkZAgree.adler32_z_agree adler _ (adler_ok_of_canon adler Hcan) (bZ_bytes d)).
  symmetry. apply adler32_z_spec_canon; [exact Hcan | lia].
Qed.

Theorem adler32_z_run6a_ok : adler32_z_run6a.
Proof.
  unfold adler32_z_run6a.
  intros mem regs adler P d usp ra Hrd Ha Hcan HP Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, ADLER_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold ADLER_FR6A in Hbuf'. pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 160) 160 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 160 + 160) with usp in ST by lia.
  pose proof (kit_buf mem P d HP ltac:(lia) Hrd SZB) as CB.
  pose proof (AdlA_closed.adler32_z_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 160) adler P (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB H10 Ha H11 HP ltac:(rewrite LB, SP; lia)
                ltac:(rewrite LB; exact H12) CB) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *) specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 160 regs AddrA.f_adler32_z mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal.
  rewrite (CkZAgree.adler32_z_agree adler _ (adler_ok_of_canon adler Hcan) (bZ_bytes d)).
  symmetry. apply adler32_z_spec_canon; [exact Hcan | lia].
Qed.

Theorem adler32_null_run6a_ok : adler32_null_run6a.
Proof.
  unfold adler32_null_run6a.
  intros mem regs usp ra Hs1 Hs2 Hmap MI SB SZ0 Hret H1 H2 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, ADLER_FR6A in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 160) 160 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 160 + 160) with usp in ST by lia.
  pose proof (AdlA_closed.adler32_null_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 160)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB H11 H12) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *) specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 160 regs AddrA.f_adler32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & REST).
  exists r, m'. split; [exact RUN | exact REST].
Qed.

Theorem crc32_run6a_ok : crc32_run6a.
Proof.
  unfold crc32_run6a.
  intros mem regs crc P d usp ra Hrd Hc HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold CRC_FR6A in Hbuf'. pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (kit_buf mem P d HP ltac:(lia) Hrd SZB) as CB.
  pose proof (Contracts.Crc.Asan.crc32_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144) crc P (Z.of_nat (length d))
                (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 Hc H11 HP ltac:(rewrite LB, SP; lia)
                H12 ltac:(lia) ltac:(rewrite LB; apply Z.mod_small; lia) CB) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *)
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 144 regs AddrA.f_crc32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal. rewrite (CkZAgree.crc32_z_agree P crc _ (bZ_bytes d)). reflexivity.
Qed.

Theorem crc32_z_run6a_ok : crc32_z_run6a.
Proof.
  unfold crc32_z_run6a.
  intros mem regs crc P d usp ra Hrd Hc HP Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold CRC_FR6A in Hbuf'. pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (kit_buf mem P d HP ltac:(lia) Hrd SZB) as CB.
  pose proof (Contracts.Crc.Asan.crc32_z_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144) crc P (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 Hc H11 HP ltac:(rewrite LB, SP; lia)
                ltac:(rewrite LB; exact H12) CB) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *)
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 144 regs AddrA.f_crc32_z mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal. rewrite (CkZAgree.crc32_z_agree P crc _ (bZ_bytes d)). reflexivity.
Qed.

Theorem crc32_null_run6a_ok : crc32_null_run6a.
Proof.
  unfold crc32_null_run6a.
  intros mem regs usp ra Hs1 Hs2 Hmap MI SZ0 Hret H1 H2 H11.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (CrcA_z.crc32_null_proofA (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) H11 ltac:(apply rng_any; try rewrite SP; lia)) as K.
  destruct (finish_frame6a 144 regs AddrA.f_crc32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & REST).
  exists r, m'. split; [exact RUN | exact REST].
Qed.

Theorem crc32_combine_run6a_ok : crc32_combine_run6a.
Proof.
  unfold crc32_combine_run6a.
  intros mem regs crc1 crc2 len2 usp ra B1 B2 B3 Hs1 Hs2 Hmap MI SB TB SZ0 Hret H1 H2 H10 H11 H12.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, COMB_FR6A in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 16) 16 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 16 + 16) with usp in ST by lia.
  pose proof (CrcA_comb.crc32_combine_proofA (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 16) crc1 crc2 len2
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_COMBINE_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 H11 H12 B1 B2 B3) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *)
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 16 regs AddrA.f_crc32_combine mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & REST).
  exists r, m'. split; [exact RUN | exact REST].
Qed.

Theorem crc32_combine_gen_run6a_ok : crc32_combine_gen_run6a.
Proof.
  unfold crc32_combine_gen_run6a.
  intros mem regs len2 usp ra B3 Hs1 Hs2 Hmap MI SB TB SZ0 Hret H1 H2 H10.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, COMB_FR6A in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 16) 16 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 16 + 16) with usp in ST by lia.
  pose proof (CrcA_gen.crc32_combine_gen_proofA (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 16) len2
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_GEN_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 B3) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *)
  specialize (K ltac:(apply rng_any; lia) ltac:(apply rng_any; lia) ltac:(apply rng_any; try rewrite SP; lia)).
  destruct (finish_frame6a 16 regs AddrA.f_crc32_combine_gen mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & REST).
  exists r, m'. split; [exact RUN | exact REST].
Qed.

Theorem adler32_combine_run6a_ok : adler32_combine_run6a.
Proof.
  unfold adler32_combine_run6a.
  intros mem regs ad1 ad2 len2 ra B1 B2 B3 MI Hret H1 H10 H11 H12.
  pose proof (AdlA_closed.adler32_combine_A (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem ad1 ad2 len2 MI H10 H11 H12 B1 B2 B3) as K.
  (*               (proof only): r2's rng_aimg / rng_aimg_sh are abbreviations, so K is already unfolded *) specialize (K ltac:(apply rng_any; lia)).
  exact (finish_leaf6a regs AddrA.f_adler32_combine mem _ _ ra H1 Hret K).
Qed.

Theorem crc32_combine_op_run6a_ok : crc32_combine_op_run6a.
Proof.
  unfold crc32_combine_op_run6a.
  intros mem regs crc1 crc2 op ra B1 B2 B3 B4 Hret H1 H10 H11 H12.
  pose proof (CrcA_cop.crc32_combine_op_proofA (fun _ _ => True)
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem crc1 crc2 op H10 H11 H12 B1 B2 B3 B4) as K.
  exact (finish_leaf6a regs AddrA.f_crc32_combine_op mem _ _ ra H1 Hret K).
Qed.

End FXG.
