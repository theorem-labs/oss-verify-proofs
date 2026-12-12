(** * ZL2W.RtM3InstZ — m3_inst with its zlib, libc, file and inflate-file premises discharged (          ,
              ; the second pass of "m3 at RtEnvLX").  NEW.

    The instance's zlib stacks [zstk_inst] are the arms' own (W5P/P/Zlib_iface's Z_*_STACK; memset's is 0).
    Discharged here, each by conversion of an arm that restates the M2 contract at the instance:
    - deflateInit2_ / deflateEnd from the G switch (GSwitchG, under its one premise DFG_DD_ALL, DM0InitAll);
    - inflateInit2_ / inflateEnd from IBiRT / IBeRT;
    - memset / memcmp / memchr / memcpy from ZL2L/RtLibcLX; open / read / close / fstat / getcwd /
      __errno_location from ZL2L/RtFileC (4144 <= fcstk);
    - the file-mode inflate call (icf_z) from RtM2IcF.ic_file.
    m3_inst_z keeps as premises the stack budgets (FCSTK, HRI, HIC, HDS, HRE, HSD, CSTK_MALLOC, CSTK_FREE, HICF:
                  's RtStkInst proves them at its constants) and the six call contracts (DEFLATE, DEFLATEF, INFLATE,
    BOUND, COMPRESS2, UNCOMPRESS2: their producers own them). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.RtM2Defs asan_ubsan_agrees.ZL2W.RtM2MemDefs asan_ubsan_agrees.ZL2W.RtM2ZDefs asan_ubsan_agrees.ZL2W.RtM2Run asan_ubsan_agrees.ZL2W.RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0InitAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2ICGenDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM3Inst RtM2IcF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2L Require Import RtEnvLaws RtEnvLXClient RtRepLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBiRT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBeRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2L Require RtLibcLX RtFileC.
Import ListNotations.
Open Scope Z_scope.

Module RMSz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RGXz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module GSz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchG.
Module IBiz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBiRT.
Module IBez := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBeRT.

Section Z.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
(** the G switch's one premise, proved in live M0J/DM0InitAll (         ) *)
Let HDD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.DFG_DD_ALL :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0InitAll.dfg_dd_all.

Local Notation z := (RMSz.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (RGXz.dsrG RMSz.gptr RMSz.gaddr).
Local Notation dsown := (RGXz.dsownG RMSz.gptr).

(** the zlib callees' stacks: the arms' own *)
Definition zstk_inst (k : rt_zcallee) : Z :=
  match k with
  | ZDInit => Z_DEFLATEINIT_STACK | ZDeflate => Z_DEFLATE_STACK | ZDEnd => Z_DEFLATEEND_STACK
  | ZIInit => Z_INFLATEINIT_STACK | ZInflate => Z_INFLATE_STACK | ZIEnd => Z_INFLATEEND_STACK
  | ZMemset => 0
  end.

Lemma dinit_z : rt_dinit_spec z addr env frame client zstk_inst dsr dsown.
Proof.
  first [ exact (GSz.rt_dinit_brGS cu u2win Z_DEFLATEINIT_STACK eq_refl HDD)
        | (eapply GSz.rt_dinit_brGS; first [reflexivity| exact HDD]) ].
Qed.

Lemma dend_z : rt_dend_spec z addr env frame client zstk_inst dsr dsown.
Proof.
  first [ exact (GSz.rt_dend_brGS cu u2win Z_DEFLATEEND_STACK eq_refl)
        | exact (GSz.rt_dend_brGS cu u2win Z_DEFLATEEND_STACK eq_refl HDD)
        | (eapply GSz.rt_dend_brGS; first [reflexivity| exact HDD]) ].
Qed.

Lemma iinit_z : rt_iinit_spec z addr env frame client zstk_inst isr isown.
Proof.
  first [ exact (IBiz.rt_iinit_br cu u2win Z_INFLATEINIT_STACK eq_refl)
        | (eapply IBiz.rt_iinit_br; reflexivity) ].
Qed.

Lemma iend_z : rt_iend_spec z addr env frame client zstk_inst isr isown.
Proof.
  first [ exact (IBez.rt_iend_br cu u2win Z_INFLATEEND_STACK eq_refl)
        | (eapply IBez.rt_iend_br; reflexivity) ].
Qed.

(** the C library at RtEnvLX:             's RtLibcLX (window JU2), at every stack *)
Lemma mon_reff_z : rt_eff_spec_monad RMSz.reff.
Proof. unfold rt_eff_spec_monad. repeat split; intros; reflexivity. Qed.

Lemma memset_z : rt_memset_spec env frame client zstk_inst.
Proof. exact (RtLibcLX.rt_memset_okX zstk_inst). Qed.
Lemma memcmp_z : forall cstk : rt_callee -> Z, rt_memcmp_spec addr env frame cstk.
Proof. exact RtLibcLX.rt_memcmp_okX. Qed.
Lemma memchr_z : forall stk : Z, rt_memchr_cspec addr env frame stk.
Proof. exact RtLibcLX.rt_memchr_okX. Qed.
Lemma memcpy_z : forall stk : Z, rt_memcpy_cspec addr env frame stk.
Proof. exact RtLibcLX.rt_memcpy_okX. Qed.

(** open / read / close at RtEnvLX:             's RtFileC (window JU2); the model's three effects are C's by
    reflexivity (RtMSpec r1's s_open answers -1 on errors,         ) *)
Lemma e_open_reff : forall name, e_open RMSz.reff name = RtFileC.s_open_c name.
Proof. intros name. reflexivity. Qed.
Lemma e_read_reff : forall fd b want, e_read RMSz.reff fd b want = RtFileC.s_read_c fd b want.
Proof. intros fd b want. reflexivity. Qed.
Lemma e_close_reff : forall fd, e_close RMSz.reff fd = RtFileC.s_close_c fd.
Proof. intros fd. reflexivity. Qed.
(** fstat and getcwd: the model's effects are C's by reflexivity as well *)
Lemma e_fstat_reff : forall fd, e_fstat RMSz.reff fd = RtFileC.s_fstat_c fd.
Proof. intros fd. reflexivity. Qed.
Lemma e_getcwd_reff : e_getcwd RMSz.reff = RtFileC.s_getcwd_c.
Proof. reflexivity. Qed.

Section Files.
Variable fcstk : Z.
(** the largest file callee's budget is getcwd's (its one-page      ) *)
Hypothesis FCSTK : 4144 <= fcstk.
Lemma open_z : rt_open_spec RMSz.reff addr env frame (fun _ => fcstk).
Proof. eapply RtFileC.rt_open_ok; first [exact e_open_reff | cbn; lia]. Qed.
Lemma read_z : rt_read_spec RMSz.reff addr env frame (fun _ => fcstk).
Proof. eapply RtFileC.rt_read_ok; first [exact e_read_reff | exact e_open_reff | exact e_close_reff | cbn; lia]. Qed.
Lemma close_z : rt_close_spec RMSz.reff addr env frame (fun _ => fcstk).
Proof. eapply RtFileC.rt_close_ok; first [exact e_close_reff | exact e_read_reff | exact e_open_reff | cbn; lia]. Qed.
Lemma fstat_z : rt_fstat_spec RMSz.reff addr env frame client (fun _ => fcstk).
Proof.
  eapply RtFileC.rt_fstat_ok;
    first [exact e_fstat_reff | exact e_getcwd_reff | exact e_close_reff | exact e_read_reff | exact e_open_reff
          | cbn; lia].
Qed.
Lemma getcwd_z : rt_getcwd_spec RMSz.reff addr env frame client (fun _ => fcstk) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMallocRep.RERRNO.
Proof.
  eapply RtFileC.rt_getcwd_ok;
    first [exact e_getcwd_reff | exact e_fstat_reff | exact e_close_reff | exact e_read_reff | exact e_open_reff
          | cbn; lia].
Qed.
Lemma errno_z : rt_errno_spec addr env frame (fun _ => fcstk) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMallocRep.RERRNO.
Proof. exact (RtFileC.rt_errno_ok (fun _ => fcstk)). Qed.
End Files.

(** ** m3 at the instance with these rows discharged.  Left as premises: the stack budgets, the deflate / inflate
    calls' contracts (the G full / file switches and IBrRT2 at (R'), window JV), the compress2 family (unit-d's
    pkg-c2fam-ud-r1), and the file-mode inflate call (g-residue's RtM2IcF). *)
Section Top.
Variables (cstk : rt_callee -> Z) (hstk : rt_hcallee -> Z) (icstk fcstk : Z).
Hypothesis FCSTK : 4144 <= fcstk.
Hypothesis HRI : 0 <= zstk_inst ZMemset /\ 0 <= zstk_inst ZDInit /\ 0 <= zstk_inst ZIInit /\ 0 <= cstk RCMalloc
  /\ 48 + zstk_inst ZMemset <= hstk HRunInit /\ 48 + zstk_inst ZDInit <= hstk HRunInit
  /\ 48 + zstk_inst ZIInit <= hstk HRunInit /\ 48 + cstk RCMalloc <= hstk HRunInit.
Hypothesis HIC : 0 <= zstk_inst ZInflate /\ 0 <= cstk RCMemcmp /\ 64 + zstk_inst ZInflate <= icstk
  /\ 64 + cstk RCMemcmp <= icstk.
Hypothesis HDS : 0 <= zstk_inst ZDeflate /\ 0 <= icstk /\ 144 + zstk_inst ZDeflate <= hstk HDeflateStep
  /\ 144 + icstk <= hstk HDeflateStep.
Hypothesis HRE : 0 <= zstk_inst ZDEnd /\ 0 <= zstk_inst ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk_inst ZDEnd <= hstk HRunEnd /\ 32 + zstk_inst ZIEnd <= hstk HRunEnd /\ 32 + cstk RCFree <= hstk HRunEnd.
Hypothesis HSD : 16 <= hstk HStreamDone.
Hypothesis CSTK_MALLOC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMalloc_iface.RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.MallocP.RMalloc_iface.RFREE_STACK <= cstk RCFree.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk_inst dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk_inst dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk_inst isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
(** the file-mode inflate call: g-residue's plain RtM2IcF r4 (L_owr-free), its read at the file callees' stack *)
Hypothesis HICF : 0 <= fcstk /\ 64 + fcstk <= icstk.
Lemma icf_z : forall (fd : Z) (eb : RMSz.gptr),
  ic_gen_spec RMSz.reff z addr env frame client dsr isr dsown isown icstk
    (fun r s m R => es_rel addr (m_es z r) 0 m R /\ RtM2FileDefs.fcmp z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Proof.
  intros fd eb. eapply RtM2IcF.ic_file;
    first [ exact rt_env_lawsS | exact mon_reff_z | exact dsr_k_lx | exact isr_k_lx
          | exact rx_cmono | exact rx_cstate | exact rx_csub | exact rx_fclient | exact rx_cwl
          | exact INFLATE | exact (memcmp_z cstk) | exact (read_z fcstk FCSTK)
          | (destruct HIC as (HI1 & HI2 & HI3 & HI4); destruct HICF as (HF1 & HF2);
             repeat split; assumption)
          | eassumption ].
Qed.

Theorem m3_inst_z : forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (c : rt_cl) (s : PState) (lo D SZ : Z)
    (bs : list byte),
  env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 32 <= bv_unsigned sp - 992 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 992) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 992) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 992 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells RtImage.rt_psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ ->
  implM RtImage.rt_psegs (rt_fuzz_one RMSz.reff z fuel (map (fun b => bv_unsigned b) bs)) s
    (RtM3.m3_post env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (Z_to_bv 64 rt_entry_entry) fc None m (seg_rom RtImage.rt_psegs)).
Proof.
  intros. eapply (RtM3Inst.m3_inst cu u2win cstk hstk zstk_inst icstk fcstk);
    first [ exact dinit_z | exact dend_z | exact iinit_z | exact iend_z | exact memset_z
          | exact (memcmp_z cstk) | exact (memchr_z fcstk) | exact (memcpy_z fcstk)
          | exact (open_z fcstk FCSTK) | exact (read_z fcstk FCSTK) | exact (close_z fcstk FCSTK)
          | exact (fstat_z fcstk FCSTK) | exact (getcwd_z fcstk FCSTK) | exact (errno_z fcstk)
          | exact icf_z | eassumption ].
Qed.
End Top.

End Z.
