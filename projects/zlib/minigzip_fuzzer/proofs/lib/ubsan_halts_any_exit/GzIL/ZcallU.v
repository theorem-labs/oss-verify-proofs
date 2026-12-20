(* pc-inflate U5 (b), 2026-11-04: the UBSan twin of GzIL/ZcallP (       , HNE-2 plain P4b), on minigzip-ubsan
   (DU/AddrU, DU/DUImg.psegs = Tgt_minigzip_fuzzer_ubsan's segments, convertible with MgU.Lib.ImageU.usegs).
   updatewindow + 0x6c (J6U's FL_A_ZW) is `jalr ra, 0(a3)` with a3 = strm->zalloc = zcalloc, a1 = 1 << wbits, a2 = 1
   (ICall6.inflate_fl_W's hand-over). minigzip-ubsan's zcalloc (4 instructions, as plain's) is a0 := (a2 * a1) mod 2^32,
   then `j malloc` (malloc = lite_malloc.c's default_malloc by weak alias; it enters mallocng). The run ends at malloc's
   entry with ra = updatewindow + 0x70 (FL_A_ZB, where ICall6B / ICallN6 resume) and a0 = the size. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import InflCtx6 InflArmLib6 FlInf6u.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition ilZcU : cfg := CFG [] [] [] [AddrU.f_malloc] [].

Lemma zcalloc_to_malloc_u : forall R M (sz : Z),
  getr R 13 = zw AddrU.f_zcalloc -> getr R 11 = zw sz -> getr R 12 = zw 1 -> 0 <= sz < 2 ^ 32 ->
  exists R',
    msteps DUImg.psegs (mkst R (Z_to_bv 64 FL_A_ZW) M s6u_rom) (mkst R' (Z_to_bv 64 AddrU.f_malloc) M s6u_rom)
    /\ getr R' 10 = zw sz /\ getr R' 1 = zw FL_A_ZB
    /\ (forall rg, reg_in rg [1; 10]%bv = false -> getr R' rg = getr R rg).
Proof.
  intros R M sz G13 G11 G12 Hsz.
  symex DUImg.psegs ilZcU 8%nat (@nil bool) (@nil (option expr))
    [(13, ELit AddrU.f_zcalloc); (11, EVar 32%nat); (12, ELit 1)] [(32%nat, 2 ^ 32)] NoRegions [sz] NoVals F0 F0'
    (mkst R (Z_to_bv 64 FL_A_ZW) M s6u_rom) R' HR' Hfr Hms.
  all: try arm_side.
  all: try match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTZ" G end.
  exists R'. split; [by_run Hms|].
  symex_reg HR' (10%bv : reg) as Q10. symex_reg HR' (1%bv : reg) as Q1.
  split; [rewrite Q10; f_equal; rewrite ?Z.mul_1_l, ?Z.mul_1_r, ?Z.mod_small by lia; first [reflexivity | lia | idtac "Q10" ] |].
  split; [rewrite Q1; reflexivity|].
  fr_weak Hfr.
Qed.

End FXG.
