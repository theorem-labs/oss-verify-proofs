(*             (            ,    ): retarget_r5 (AddrA): its one AUTO name (printf_common's entry pc); the comment's address as symbol+offset (it named a
   layout 0x1c8 above the code's pcs, as I_pcgWalkH's comments: printf_common's entry) *)
(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 ab0489cc1602103a6a4378a73dbebfe4 *)
(*         (B7 AFPR gap 5,           , DEV): the statement of ASan's printf_common(ctx, format, aq) (_ZL13printf_commonPvPKcS_+0x0) with a %s
   argument allowed in HighMem as well as in the image. AsanW/I_printf_commonG.pcg_stmt (mmap-port's, proved by
   AsanW/I_pcgWalk.pcg_proof) asks every %s string to lie in the image (pc_str: 65536 <= a, a + |s| + 1 <= GLOBALS_TOP);
   main's diagnostics print argv strings, which lie on the stack. pc_strH keeps pc_str as its first case and adds the
   HighMem case: the string and its NUL clean, above printf_common's entry sp (its frame writes stay below), below
   2^47. Statement only;         proves it (D6A/I_pcgWalkH.pcg_proofH).
   r2 (       ,           ): the HighMem case also gives a length bound (`zlength s < 2 ^ 30`, as fpr_str_okA's): the
   %s read check (I_pcgWalkH.rchk) asks N <= 2^40, and 2^47 - KHIGH does not give it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Notation mem := (word -> option byte).

(** a %s string printf_common reads and read-checks: in the image (pc_str), or in HighMem at or above [spc] *)
Definition pc_strH (RNG : footprint) (m : mem) (spc a : Z) (s : list Z) : Prop :=
  pc_str RNG m a s
  \/ (bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
      /\ KHIGH <= a /\ spc <= a /\ a + zlength s + 1 <= 2 ^ 47
      /\ zlength s < 2 ^ 30   (* r2 (       ): the read check's N <= 2^40 *)
      /\ rng RNG a (zlength s + 1)   (* r1 (              ): strlen's reads of the string and its NUL *)
      /\ exists RLO RHI, shclean m a (a + zlength s + 1) RLO RHI /\ rng RNG (shad RLO) (shad RHI - shad RLO)).

Definition pc_argH (RNG : footprint) (m : mem) (spc : Z) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => pc_strH RNG m spc (bv_unsigned w) s
  | _ => True
  end.
Fixpoint pc_argsH (RNG : footprint) (m : mem) (spc : Z) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => pc_argH RNG m spc w a /\ pc_argsH RNG m spc slots' args'
                  end
  end.

(** AsanW/I_printf_commonG.pcg_stmt with pc_argsH at printf_common's entry sp for the arguments *)
Definition pcg_stmtH : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo A VA : Z) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z),
    a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    pc_str RNG m A fmt -> pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    bytes_at asegs m VA (u64s slots) -> pc_argsH RNG m (bv_unsigned sp) slots args ->
    (VA + 8 * zlength slots <= lo \/ bv_unsigned sp <= VA) -> 0 <= VA -> VA + 8 * zlength slots <= 2^64 ->
    mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCG_STK -> KHIGH <= lo ->
    ashenv m ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).

(** the image-only case is mmap-port's statement *)
Lemma pc_argsH_of_pc_args : forall RNG m spc slots args, pc_args RNG m slots args -> pc_argsH RNG m spc slots args.
Proof.
  intros RNG m spc slots args. revert slots. induction args as [|a args IH]; intros slots H; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [pc_args pc_argsH] in H |- *; [exact H|].
  destruct H as [Ha Hr]. split; [| exact (IH slots Hr)].
  destruct a; cbn [pc_arg pc_argH] in *; try exact I. left. exact Ha.
Qed.

End CANSEC1.
