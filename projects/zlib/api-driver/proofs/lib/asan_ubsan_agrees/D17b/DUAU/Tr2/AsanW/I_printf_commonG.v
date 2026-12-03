(*                      (                     , owner;                    /       ; VSN gap walk from DUA CalleeSnp6aP, 47 AU twins missing; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/I_printf_commonG.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                       (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-DEC 65536 = 2^16 (also the image floor,         on AU as on DUA): values, unchanged; word sweep of its d_ words on both ELFs (                    ;                   ): 0 EQUAL, 0 RELOC (same-named symbol + offset), 0 DIFFERENT, 0 BSS, 0 without size. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                        (                          ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/I_printf_commonG.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/I_printf_commonG.v
   (0 replay lines), unchanged: its one literal is a function entry (AddrA name). Same names. *)
(* reloc14 55a04e255fb6ff2f398bf92a174431db *)
(* mmap-port ((d), printf on ASan): the contract of ASan's printf_common(ctx, format, aq) ([a1115]) for every format
   Common/PrintfL models (flags, width, precision, l / ll; d i u x X s), in the footprint form: it read-checks the
   format and every %s argument (each in a clean region: shclean over its bytes and NUL) and walks the va cells, and
   changes only its stack window (AsanW/I_printf_lib.printf_common_post, u2's). Statement only; the proof is
   I_printf_commonG_proof. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg StdioFiles Stdio_kit I_printf_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Notation mem := (word -> option byte).

(** printf_common's stack: its frame 2240 and the deepest callee (__asan_region_is_poisoned, 80) *)
Definition PCG_STK : Z := 2320.

(** a string printf_common reads and read-checks: NUL-terminated in the read-only image, its bytes and NUL clean *)
Definition pc_str (RNG : footprint) (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ 65536 <= a /\ a + zlength s + 1 <= GLOBALS_TOP
  /\ exists RLO RHI, shclean m a (a + zlength s + 1) RLO RHI /\ rng RNG (shad RLO) (shad RHI - shad RLO).

(** the va cells: a %s argument's string as above; the others unconstrained *)
Definition pc_arg (RNG : footprint) (m : mem) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => pc_str RNG m (bv_unsigned w) s
  | _ => True
  end.
Fixpoint pc_args (RNG : footprint) (m : mem) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => pc_arg RNG m w a /\ pc_args RNG m slots' args'
                  end
  end.

(** the string premises survive writes above the image that keep the shadow (appW) *)
Lemma disjoint_from_above : forall (W : list (Z * Z)) G a n,
  Forall (fun iv => G <= fst iv) W -> a + n <= G -> disjoint_from W a n.
Proof.
  intros W G a n HW Ha. induction HW as [|[lo hi] W Hlo HW IH]; cbn [disjoint_from fst] in *; [exact I|].
  split; [left; lia | exact IH].
Qed.

Lemma pc_str_munch : forall RNG m m' W a s,
  pc_str RNG m a s -> munch W m m' -> wmono asegs m m' -> appW W -> Forall (fun iv => GLOBALS_TOP <= fst iv) W ->
  pc_str RNG m' a s.
Proof.
  intros RNG m m' W a s (BY & HF & A0 & AH & RLO & RHI & SH & RR) MU WM AW HW.
  split; [|split; [exact HF|split; [exact A0|split; [exact AH|]]]].
  - eapply bytes_at_transport; [exact BY | exact MU |]. eapply disjoint_from_above; [exact HW|].
    rewrite length_app, zb_length. cbn [length]. unfold zlength in AH. lia.
  - exists RLO, RHI. split; [|exact RR]. eapply shclean_transport_app; [exact SH | exact MU | exact WM | exact AW |].
    unfold zlength. lia.
Qed.

Lemma pc_args_munch : forall RNG m m' W slots args,
  pc_args RNG m slots args -> munch W m m' -> wmono asegs m m' -> appW W -> Forall (fun iv => GLOBALS_TOP <= fst iv) W ->
  pc_args RNG m' slots args.
Proof.
  intros RNG m m' W slots args. revert slots. induction args as [|a args IH]; intros slots H MU WM AW HW; [destruct slots; exact I|].
  destruct slots as [|w slots]; cbn [pc_args] in H |- *; [destruct H|].
  destruct H as [Ha Hr]. split; [| exact (IH slots Hr MU WM AW HW)].
  destruct a; cbn [pc_arg] in *; try exact Ha. eapply pc_str_munch; eassumption.
Qed.

(** printf_common(ctx = a0, format = A, aq = VA): the format with its NUL modelled by PrintfL (pass 1 and the pieces
    succeed, no floating conversion), the va cells at VA *)
Definition pcg_stmt : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo A VA : Z) (fmt : list Z) (slots : list word) (args : list parg)
         (ps : list (list Z)) (r : Z),
    a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
    pc_str RNG m A fmt -> pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    bytes_at asegs m VA (u64s slots) -> pc_args RNG m slots args ->
    (VA + 8 * zlength slots <= lo \/ bv_unsigned sp <= VA) -> 0 <= VA -> VA + 8 * zlength slots <= 2^64 ->
    mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PCG_STK -> KHIGH <= lo ->
    ashenv m ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (printf_common_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f__ZL13printf_commonPvPKcS_) fc None m (seg_rom asegs)).

End CANSEC1.
