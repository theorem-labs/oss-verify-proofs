(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link (                ) *)
(* reloc_lits: moved to the unpatched link (             ) *)
(* kreplay: replayed numerals moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* kreplay: replayed numerals moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* u2_text_fix_mu: image module and pc module moved to minigzip-ubsan (MU) *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
(* kreplay (earlier pass, note): replayed numerals moved to the unpatched link *)
(* reloc_lits (earlier pass, note): moved to the unpatched link (gzio-ubsan5) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Export Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Usegs.
(* u2_fix_libimage: t3k-ue-1's Lib.Image.usegs is GzU.Usegs.usegs here (k1r's Lib.Image has no usegs) *)
Ltac2 kr_t_Stdio_iface () := "C5ARocqVerifyHarness?AgentSubmission4Spec5Monad1MC5ARocqVerifyHarness?AgentSubmission4Spec5Stdio6upd_soC5ARocqVerifyHarness?AgentSubmission4Spec5Monad5mbindC5ARocqVerifyHarness?AgentSubmission4Spec5Monad5implMI5ARocqVerifyHarness?AgentSubmission4Spec5Stdio9stdout_st00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsI47Corelib4Init9Datatypes4unit00K47Corelib4Init9Datatypes4unit01c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface@stdio_write_postc5ARocqVerifyHarness?AgentSubmission1U;Stdio_ifaceCstdout_writefn_postK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface<stderr_wfileI47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic2ex00C5ARocqVerifyHarness?AgentSubmission1U4Exit;stderr_fileK47Corelib4Init5Logic2ex01C5ARocqVerifyHarness?AgentSubmission1U6Layout:file_cellsC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z4landI47Corelib4Init5Logic2eq00C5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface=stderr_wfile0C56Stdlib6ZArith6BinInt1Z3powK47Corelib4Init5Logic3and01I47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltc5ARocqVerifyHarness?AgentSubmission1U;Stdio_ifaceCstderr_wfile0_wfilec5ARocqVerifyHarness?AgentSubmission1U;Stdio_ifaceAstderr_wfile_file".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Usegs.usegs.
Notation mem := (word -> option byte).

Section StdioRules.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Lemma implM_rdso : forall {A} (f : stdout_st -> M St A) (s : St) Q ms,
    implM usegs (f (get_so s)) s Q ms -> implM usegs (Monad.mbind (rd_so get_so) f) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Stdio_iface ()) ["StdioRules"] "h01Ah11Hh21Qh31fh42msh51sp;2p;7p,2StR0p4p300R1g0000R2p4p710p8P1p1000ap4p710p8p200R1P2p4p7210p8P1p1001Wp4p73110p8P1g002LR3p4p73110p8P2j21TP3j70Tg003Af1R3,10[f2R2g004<R4p-0[\0[P0g005Cf4f3p,6get_soP2O1O1P2P3f0R3F0P3W1X44W2X50W3X01o"). Qed.
  Lemma implM_updso : forall {A} (g : stdout_st -> stdout_st) (f : unit -> M St A) (s : St) Q ms,
    implM usegs (f tt) (set_so (g (get_so s)) s) Q ms -> implM usegs (Monad.mbind (upd_so get_so set_so g) f) s Q ms.
Proof.
ltac2:(KReplay.run1 (kr_t_Stdio_iface ()) ["StdioRules"] "h01Ah11Hh21Qh31fh41gh52msh61sp;2p;7p200R0g0000R1p4p7210p8P0p1001Wp4p73110p8P0g002LR2p4p73110p8P1j21TP2j70Tg003AR2P2[g0067p,2StR2f2R1'1[f3R3g004<R4p-0[\2[P2g005Cf5P3g006WO1p,6set_sof4p,6get_soP1O1O1P1O2f1f0R1F0P1W1X54W2X62W3W4X00o"). Qed.

End StdioRules.

Definition STDIO_WRITE : Z := (symaddr Symbols.Ubsan.s___stdio_write).
Definition STDIO_WRITE_DEPTH : Z := 112.

Section StdioWrite.
  Context {St : Type}.

  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ rw_cells usegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Definition stdio_write_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells usegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at usegs m B (to_bytes buf) ->
      bytes_at usegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv usegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (zlength buf + zlength s <= 2^26) -> (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (S = 0 \/ 0 < zlength s) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (B + zlength buf <= lo \/ bv_unsigned sp <= B) ->
      implM usegs (stdio_writev (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___stdio_write)) fc None m (seg_rom usegs)).
End StdioWrite.

Definition wfn_of (so : stdout_st) : Z := if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE.
Definition lbf_of (so : stdout_st) : Z := if so_lbf_nl so then 10 else 0xffffffff.
Definition stdout_cells (so : stdout_st) (flags mode : word) (tail : list byte) : list cell :=
  file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so)) RSTDOUT_BUF (wfn_of so) RSTDOUT_BUF 1024 1 mode (lbf_of so) tail.

Definition STDOUT_WRITE_DEPTH : Z := 144.

Section StdoutWrite.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition so_after (so : stdout_st) : stdout_st :=
    mkStdout true [] (if so_first so then false else so_lbf_nl so) false.

  Definition stdout_writefn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (flags mode : word) (tail : list byte) (l : Z) (lo : Z) (canary : word) (m : mem) (st : St)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(bv_unsigned sp - STDOUT_WRITE_DEPTH, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ rw_cells usegs m' RSTDOUT (stdout_cells (so_after (get_so st)) flags mode tail)
      /\ ssp_cells m' canary
      /\ st' = set_so (so_after (get_so st)) st.

  Definition stdout_writefn_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (flags mode : word) (tail : list byte) (s : list Z) (S lo : Z) (canary : word),
      let so := get_so st in
      so_active so = true ->
      rw_cells usegs m RSTDOUT (stdout_cells so flags mode tail) ->
      Z.land (bv_unsigned flags) 64 = 0 ->
      bytes_at usegs m RSTDOUT_BUF (to_bytes (so_buf so)) -> (zlength (so_buf so) <= 1024) ->
      bytes_at usegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDOUT_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv usegs m ->
      (zlength s <= 2^26 - 1024) -> (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (S = 0 \/ 0 < zlength s) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= RSTDOUT \/ RSTDOUT + 232 <= S))) ->
      implM usegs (stdout_writefn get_so set_so s) st
            (stdout_writefn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags mode tail (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (wfn_of so)) fc None m (seg_rom usegs)).
End StdoutWrite.

Definition stderr_wfile (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells usegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0.
Lemma stderr_wfile_file : forall m, stderr_wfile m -> stderr_file m.
Proof.
ltac2:(KReplay.run1 (kr_t_Stdio_iface ()) [] "p% p'0p/I45stdpp9bitvector;definitions2bv00S  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S #O1S $p/I47Corelib4Init9Datatypes6option00Q  Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S !O1[p/c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface<stderr_wfilef0O1p/I47Corelib4Init5Logic2ex00S  Q $Q $Q  Q $Q $Q  p/I47Corelib7Numbers7BinNums1Z00S %Q %Q  Q %Q %Q  p/I47Corelib4Init9Datatypes4list00Q !O1S !Q !p/I47Corelib4Init5Logic3and00S &p/C5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsS 'p/C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsS (f6p/K47Corelib7Numbers7BinNums1Z02S )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S *p/C5ARocqVerifyHarness?AgentSubmission1U6Layout:file_cellsS +f4f1f2f2Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S ,Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S -p/K47Corelib7Numbers7BinNums1Z01S .Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1S /f3Q )p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 0f0O;S 1O4p/I47Corelib4Init5Logic2eq00S 2Q %p/C56Stdlib6ZArith6BinInt1Z4landS 3p/C45stdpp9bitvector;definitions;bv_unsignedS 4Q #f4O2Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S )O2Q .O3S 5O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2h05flagsW0p/C5ARocqVerifyHarness?AgentSubmission1U4Exit;stderr_fileS 6f2O1f0Q $Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f8Q *Q 1O4Q 5O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f9Q *Q +f5f1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4Q 2Q %Q 3Q 4Q #f5O2Q )O2Q .O3O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0Q 6f6O1f0Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f;Q *Q +f7f1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4Q 2Q %Q 3Q 4Q #f7O2Q )O2Q .O3O2h04tailW0O2h04wendW0O2h01eW0O2Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f<Q *Q +f8f1f2f2Q ,Q -Q .Q /f4Q 0f0O;O4Q 2Q %Q 3Q 4Q #f8O2Q )O2Q .O3O2h04tailW0O2h04wendW0O2h01eW0Q 6f:O1f0Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f>Q *Q +f:f1f2f2Q ,Q -Q .Q /f6Q 0f0O;O4Q 2Q %Q 3Q 4Q #f:O2Q )O2Q .O3O2h04tailW0O2h04wendW0O2Q  Q %Q %Q  Q !Q !Q &Q 'Q (f?Q *Q +f;f1f3f3Q ,Q -Q .Q /f7Q 0f0O;O4Q 2Q %Q 3Q 4Q #f;O2Q )O2Q .O3O2h04tailW0O2h04wendW0Q 6f>O1f0Q %Q  Q !Q !Q &Q 'Q (fAQ *Q +f=f1f5f5Q ,Q -Q .Q /f9Q 0f0O;O4Q 2Q %Q 3Q 4Q #f=O2Q )O2Q .O3O2h04tailW0O2Q  Q !Q !Q &Q 'Q (fBQ *Q +f>f2f6f6Q ,Q -Q .Q /f:Q 0f0O;O4Q 2Q %Q 3Q 4Q #f>O2Q )O2Q .O3O2h04tailW0Q 6fBO1f0Q !Q &Q 'Q (fDQ *Q +f@f4f8f8Q ,Q -Q .Q /f<Q 0f0O;O4Q 2Q %Q 3Q 4Q #f@O2Q )O2Q .O3O2Q &Q 'Q (fEQ *Q +fAf5f9f9Q ,Q -Q .Q /f=Q 0f1O;O4Q 2Q %Q 3Q 4Q #fAO2Q )O2Q .O3Q 6fFO1f0Q 'Q (fGQ *Q +fCf7f;f;Q ,Q -Q .Q /f?Q 0f3O;O4Q 2Q %Q 3Q 4Q #fDO2Q )O2Q .O3p/K47Corelib4Init5Logic2ex01S )Q $Q $Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q 'Q (fNQ *Q 1O4h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2h05flagsW0fEQ )Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q 'Q (fMQ *Q +fIf1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4h04tailW0O2h04wendW0O2h01eW0O2h04modeW0fAQ )Q %Q %Q  Q %Q %Q  Q !Q !Q 'Q (fLQ *Q +fHf1f2f2Q ,Q -Q .Q /fDQ 0f0O;O4h04tailW0O2h04wendW0O2h01eW0f=Q )Q %Q %Q  Q !Q !Q 'Q (fKQ *Q +fGf1f?f?Q ,Q -Q .Q /fCQ 0f0O;O4h04tailW0O2h04wendW0f9Q )Q !Q !Q 'Q (fJQ *Q +fFf:f>f>Q ,Q -Q .Q /fBQ 0f0O;O4h04tailW0f5f1O4O4O4O4O4h02_HW0h01HW0f1f0O2n2001000000121000000h02H0W0h04tailW0f1f0O2i001xn2001000000121100000h02H0W0h04wendW0f1f0O2i001xn2001000000121100000h02H0W0h01eW0f1f0O2i001xn2001000000121100000h02H0W0h04modeW0f1f0O2i001xn2001000000121100000h02H0W0h05flagsW0f1f0O2i001xn2011000000121100000h02H0W0h01mW0o"). Qed.

Definition stderr_wfile0 (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells usegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (wend = 0 \/ (wend = (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) /\ e = (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z)))
    /\ 0 <= e < 2^63.
Lemma stderr_wfile0_wfile : forall m, stderr_wfile0 m -> stderr_wfile m.
Proof.
ltac2:(KReplay.run1 (kr_t_Stdio_iface ()) [] "p% p'0p/I45stdpp9bitvector;definitions2bv00S  p/K47Corelib7Numbers7BinNums1N02S !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1S #O1S $p/I47Corelib4Init9Datatypes6option00Q  Q !p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1S !O1[p/c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface=stderr_wfile0f0O1p/I47Corelib4Init5Logic2ex00S  Q $Q $Q  Q $Q $Q  p/I47Corelib7Numbers7BinNums1Z00S %Q %Q  Q %Q %Q  p/I47Corelib4Init9Datatypes4list00Q !O1S !Q !p/I47Corelib4Init5Logic3and00S &p/C5ARocqVerifyHarness?AgentSubmission3Lib4Step8rw_cellsS 'p/C5ARocqVerifyHarness?AgentSubmission3GzU5Usegs5usegsS (f6p/K47Corelib7Numbers7BinNums1Z02S )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S *p/C5ARocqVerifyHarness?AgentSubmission1U6Layout:file_cellsS +f4f1f2f2Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S ,Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S -p/K47Corelib7Numbers7BinNums1Z01S .Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1S /f3Q )p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 0f0O;S 1O4Q &p/I47Corelib4Init5Logic2eq00S 2Q %p/C56Stdlib6ZArith6BinInt1Z4landS 3p/C45stdpp9bitvector;definitions;bv_unsignedS 4Q #f4O2Q )p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1S 5O2Q .O3S 6Q &p/I47Corelib4Init5Logic2or00S 7Q 2Q %f1Q .O3S 8Q &Q 2Q %f1Q -O3S 9Q 2Q %f2Q -O3S :O2O2Q &p/C56Stdlib6ZArith6BinInt1Z2leS ;Q .f2O2p/C56Stdlib6ZArith6BinInt1Z2ltS <f2p/C56Stdlib6ZArith6BinInt1Z3powQ /Q )p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O2S )O2O2O2S =O2S >O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2h05flagsW0p/c5ARocqVerifyHarness?AgentSubmission1U;Stdio_iface<stderr_wfileS ?f2O1f0Q $Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f8Q *Q 1O4Q >O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f9Q *Q +f5f1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f5O2Q 5O2Q .O3Q =O2O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0Q ?f6O1f0Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f;Q *Q +f7f1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f7O2Q 5O2Q .O3Q =O2O2h04tailW0O2h04wendW0O2h01eW0O2Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f<Q *Q +f8f1f2f2Q ,Q -Q .Q /f4Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f8O2Q 5O2Q .O3Q =O2O2h04tailW0O2h04wendW0O2h01eW0Q ?f:O1f0Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (f>Q *Q +f:f1f2f2Q ,Q -Q .Q /f6Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f:O2Q 5O2Q .O3Q =O2O2h04tailW0O2h04wendW0O2Q  Q %Q %Q  Q !Q !Q &Q 'Q (f?Q *Q +f;f1f3f3Q ,Q -Q .Q /f7Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f;O2Q 5O2Q .O3Q &Q 7Q 8Q &Q 9Q 2Q %f3Q -O3O2O2Q &Q ;Q .f3O2Q <f3Q )O2O2O2O2O2h04tailW0O2h04wendW0Q ?f>O1f0Q %Q  Q !Q !Q &Q 'Q (fAQ *Q +f=f1f5f5Q ,Q -Q .Q /f9Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f=O2Q 5O2Q .O3Q &Q 7Q 8Q &Q 9Q 2Q %f5Q -O3S 9O2O2Q &Q ;Q .f5O2Q <f5Q )O2O2O2O2O2h04tailW0O2Q  Q !Q !Q &Q 'Q (fBQ *Q +f>f2f6f6Q ,Q -Q .Q /f:Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f>O2Q 5O2Q .O3Q &Q 7Q 2Q %f2Q .O3Q &Q :Q 2Q %f6Q -O3O2O2Q &Q ;Q .f6O2Q <f6Q )O2O2O2O2O2h04tailW0Q ?fBO1f0Q !Q &Q 'Q (fDQ *Q +f@f4f8f8Q ,Q -Q .Q /f<Q 0f0O;O4Q &Q 2Q %Q 3Q 4Q #f@O2Q 5O2Q .O3Q &Q 7Q 2Q %f4Q .O3Q &Q 2Q %f4Q -O3Q 2Q %f8Q -O3S :O2O2Q &Q ;Q .f8O2Q <f8Q )O2O2O2O2O2Q &Q 'Q (fEQ *Q +fAf5f9f9Q ,Q -Q .Q /f=Q 0f1O;O4Q &Q 2Q %Q 3Q 4Q #fAO2Q 5O2Q .O3Q &Q 7Q 2Q %f5Q .O3Q &Q 9Q 2Q %f9Q -O3S 9O2O2Q &Q ;Q .f9O2Q <f9Q )O2O2O2O2Q ?fFO1f0Q 'Q (fGQ *Q +fCf7f;f;Q ,Q -Q .Q /f?Q 0f3O;O4Q &Q 2Q %Q 3Q 4Q #fDO2Q 5O2Q .O3Q &Q 7Q 2Q %f8Q .O3Q &Q :Q 2Q %f<Q -O3S :O2O2Q &Q ;Q .f<O2Q <f<Q )O2O2O2O2Q &Q 2Q %Q 3Q 4Q #fEO2Q 5O2Q .O3Q &Q 7Q 2Q %f9Q .O3Q &Q 9Q 2Q %f=Q -O3S 9O2O2Q &Q ;Q .f=O2Q <f=Q )O2O2O2Q ?fJO1f0Q 2Q %Q 3Q 4Q #fGO2Q 5O2Q .O3Q &Q 7Q 2Q %f<Q .O3Q &Q :Q 2Q %f@Q -O3O2O2Q &Q ;Q .f@O2Q <f@Q )O2O2O2Q &Q 7Q 2Q %f=Q .O3Q &Q 9Q 2Q %fAQ -O3O2O2Q &Q ;Q .fAO2Q <fAQ )O2O2Q ?fNO1f0Q 7Q 2Q %f?Q .O3Q &Q 2Q %f?Q -O3Q 2Q %fCQ -O3O2O2Q &Q ;Q .fDO2Q <fDQ )O2O2p/K47Corelib4Init5Logic2ex01S )Q $Q $Q  Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (fVQ *Q 1O4Q 6O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0O2h05flagsW0fMQ )Q $Q $Q  Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (fUQ *Q +fQf1f2f2Q ,Q -Q .Q /f3Q 0f0O;O4Q 2Q %Q 3Q 4Q #fQO2Q 5O2Q .O3O2h04tailW0O2h04wendW0O2h01eW0O2h04modeW0fIQ )Q %Q %Q  Q %Q %Q  Q !Q !Q &Q 'Q (fTQ *Q +fPf1f2f2Q ,Q -Q .Q /fLQ 0f0O;O4Q 2Q %Q 3Q 4Q #fPO2Q 5O2Q .O3O2h04tailW0O2h04wendW0O2h01eW0fEQ )Q %Q %Q  Q !Q !Q &Q 'Q (fSQ *Q +fOf1fGfGQ ,Q -Q .Q /fKQ 0f0O;O4Q 2Q %Q 3Q 4Q #fOO2Q 5O2Q .O3O2h04tailW0O2h04wendW0fAQ )Q !Q !Q &Q 'Q (fRQ *Q +fNfBfFfFQ ,Q -Q .Q /fJQ 0f0O;O4Q 2Q %Q 3Q 4Q #fNO2Q 5O2Q .O3O2h04tailW0f=p/K47Corelib4Init5Logic3and01Q 'Q (fQQ *Q +fMfAfEfEQ ,Q -Q .Q /fIQ 0f=O;O4Q 2Q %Q 3Q 4Q #fMO2Q 5O2Q .O3f9f5O4O4O4O4O4O4h03_H0W0h02_HW0f1f0O2n2001000000121000000h02H0W0h02FLW0f1f0O2n2001000000121000000h02H0W0h01HW0f1f0O2n2001000000121000000h02H0W0h04tailW0f1f0O2i001xn2011000000121100000h02H0W0h04wendW0f1f0O2i001xn2011000000121100000h02H0W0h01eW0f1f0O2i001xn2011000000121100000h02H0W0h04modeW0f1f0O2i001xn2011000000121100000h02H0W0h05flagsW0f1f0O2i001xn2011000000121100000h02H0W0h01mW0o"). Qed.
Lemma stderr_wfile0_file : forall m, stderr_wfile0 m -> stderr_file m.
Proof.
ltac2:(KReplay.run1 (kr_t_Stdio_iface ()) [] "h01Hh11mp;1p;2g009@j10Tg009ej12Tg00:Cj11Tg00:fj13Tg00Daj16Tg00Gkj25Tg00I1j24Tg00D<#0#0#0R0#0#0#0#2#1%20#1#3[f0R0#6f1R11510'4W0W1o"). Qed.

Definition FWRITE_DEPTH : Z := 240.

Section Fwrite.
  Context {St : Type}.

  Definition fwrite_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.

  Definition fwrite_diag_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word) (s : list Z),
      stderr_wfile0 m ->
      bytes_at usegs m (bv_unsigned a0) (map (fun z => Z_to_bv 8 z) s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^25 ->
      a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FWRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned a0 + zlength s <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength s <= RSTDERR \/ RSTDERR + 232 <= bv_unsigned a0) ->
      ssp_cells m canary -> mem_inv usegs m ->
      implM usegs (stderr_fwrite s : M St unit) st
            (fwrite_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_fwrite)) fc None m (seg_rom usegs)).
End Fwrite.
