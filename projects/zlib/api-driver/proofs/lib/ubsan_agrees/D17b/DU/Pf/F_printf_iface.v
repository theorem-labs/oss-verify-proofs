(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





































 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_printf_iface () := KReplay.lz_vm "##SaC;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU2Pf>F_printf_iface8out_stmtI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00C9!wYU3Lib3Mem8bytes_atC:!xF]5DUImg5psegsC!x7@;bv_unsigned!u,W6Common<F_fmt_fp_lib2zb!v>,5Lists7ListDef6Forall!w#45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!z1>Z01!s`>t!s`@2!uqW4Spec6Prelim7zlength!tP<3pow!uj82eq00!wjA7Z_to_bv!ym[5Frame3stk!tm=sub!#3Op9OUT_DEPTH!{/_:StdioFiles;GLOBALS_TOP!syj9ssp_cells!}h_7mem_inv!xM9or!{8>3add!z9\5Monad:implM_mono!#4c<unit00!#8xupost!yNr!s}'3!wZ[6MState2MS!|?bmkRK!#8xB2!t2[8PropExec7seg_romI!#;+9?!s<2>Riscv!sE+=machine_state!#='-!xs81!#439x!#:T\!w6&6ret_pc!w:a5munchK!#<l@2!{O=prod!uz?!sF$1!zpq2SR!ukbwmono!tcq3SR3C!xY78eq_ind_rK!xw;1K!#=2;!sA92eq01!uya<!xf$_weaken!sqa7outside!y[B1!v<87and_ind!sC83not!|M84True00!s[86or!sw$!#84`1M!tG85Fals!tH;9!sC$_indK!u'=!w~b6sub_fp!#8Qustmt3!s~q;fpcall!t%$!t$q<!t$-3!#>+<mul!sC=opp!sC=lor!#A&^9Stdio_kit<FMT_FP!#Bx%!xjZ2FP4frm0!wey!#?:t<!t$-!#P\A3Sem7reg_get".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Notation mem := (word -> option byte).

(** stack depths (bytes below the entry sp a call may use, callees included) *)
Definition OUT_DEPTH : Z := 1024.        (* __fwritex -> f->write -> __stdio_write -> writev *)
Definition PC_DEPTH : Z := 5184.         (* printf_core 544 + fmt_fp 4640 *)
Definition VF_DEPTH : Z := 5552.         (* vfprintf 368 + printf_core *)
(* GLOBALS_TOP (       ): Plain/StdioFiles.v *)
Definition STATIC_SPLIT : Z := AddrU.seg1_lo.  (* [lane P] the r-- window (.rodata) below, .got/.data/.bss (the FILEs) above; UT:         *)

(* ================================================================= *)
(** ** §1 The sink interface *)
(* ================================================================= *)
Section Sink.
  Context {St : Type}.
  Variables (Fp B BS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  (** the sink's memory: the FILE struct (232 bytes) and its buffer *)
  Definition SR : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS)].

  (** SINK only depends on (and only claims writability of) SR *)
  Definition sink_frame_stmt : Prop :=
    forall (W : list (Z * Z)) (m m' : mem) (st : St),
      SINK m st -> munch W m m' -> wmono psegs m m' ->
      Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv) W ->
      Forall (fun iv => snd iv <= B \/ B + BS <= fst iv) W ->
      SINK m' st.

  (** ferror(f) is false; the flags byte is readable (printf_core's inlined out() and
      "if (ferror(f)) return -1" read it with lbu) *)
  Definition sink_flags_stmt : Prop :=
    forall m st, SINK m st -> exists fl : byte, rw_cells psegs m Fp [CB 1 [fl]] /\ Z.land (bv_unsigned fl) 32 = 0.

  Definition topok_stmt : Prop := forall a b, a <= b -> TOPOK b -> TOPOK a.

  (** THE contract of out(): [__fwritex(s, l, f)] at         with a0 = s, a1 = l, a2 = f.
      [lo]: bottom of the free stack; the source bytes [zb bs] at S are outside the
      stack below sp and outside SR. *)
  Definition out_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: SR) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at psegs m' S (zb bs).

  Definition out_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      SINK m st ->
      bytes_at psegs m (bv_unsigned a0) (zb bs) ->
      Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) ->
      a2 = Z_to_bv 64 Fp ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv psegs m ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= Fp \/ Fp + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= B \/ B + BS <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->                 (* spec 2026-09: writev's access_ok (TASK_SIZE) *)
      implM psegs (OUT bs) st
            (out_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f___fwritex) fc None m (seg_rom psegs)).

  (** the contract of ONE fmt_fp call [fmt_fp(f, y, w, p, fl, t, ps)] at        
      (a0 = f, a1:a2 = y, a3 = w, a4 = p, a5 = fl, a6 = t, a7 = ps <> 5 (BIGLPRE)) *)
  Definition fpcall_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: SR) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  (* (no range is asserted for r: printf_core re-checks it; outside [0, INT_MAX] the model is [munr]) *)

  Definition fpcall_stmt (c : Z * Z * Z * Z * Z) : Prop :=
    let '(y, w, p, fl, t) := c in
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      SINK m st ->
      y = bv_unsigned a1 + 2^64 * bv_unsigned a2 ->
      a0 = Z_to_bv 64 Fp -> a3 = Z_to_bv 64 w -> a4 = Z_to_bv 64 p -> a5 = Z_to_bv 64 fl -> a6 = Z_to_bv 64 t ->
      bv_unsigned a7 <> 5 ->
      (-2^31 <= w <= 1) -> (-2^31 <= p < 2^20) -> (0 <= fl < 2^32) -> (0 <= t < 256) -> Z.lor t 32 <> 97 ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FMT_FP_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv psegs m -> frm0 fc ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) ->
      implM psegs (OUTFP y w p fl t) st
            (fpcall_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_fmt_fp) fc None m (seg_rom psegs)).

  (* ================================================================= *)
  (** ** §2 printf_core *)
  (* ================================================================= *)

  (** the argument slots: [va_area m VA slots] (Ref/F_pop_arg.v: consecutive 8-byte slots at
      VA, the va_list cell holds VA + 8*i) against the model's arguments.  A %s string is
      a C string [zb s ++ 0 :: slack] at the slot's address with the usual 8-byte-word
      slack (FRAMEWORK §12), outside the stack-below-sp and outside the sink. *)
  Definition arg_ok (m : mem) (lo sp ap : Z) (slot : word) (a : parg) : Prop :=
    match a with
    | PA_s s => exists slack : list byte,
        bytes_at psegs m (bv_unsigned slot) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256) s
        /\ ((- (bv_unsigned slot + zlength s + 1)) mod 8 <= zlength slack)
        /\ 0 < bv_unsigned slot
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= ap \/ ap + 8 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 <= 2^47)             (* spec 2026-09: below TASK_SIZE *)
    | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
    | PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
    | PA_g d => bv_unsigned slot = d
    | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64      (* [DSL M1b] long / long long *)
    | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u                   (* [DSL M1b] unsigned long / unsigned long long *)
    end.
  Fixpoint args_ok (m : mem) (lo sp ap : Z) (slots : list word) (args : list parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => arg_ok m lo sp ap w a /\ args_ok m lo sp ap slots' args'
                    end
    end.

  Definition printf_core_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (AP lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: (AP, AP + 8) :: SR) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells psegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX).

  (** printf_core(f, fmt, ap, nl_arg, nl_type): a0 = f, a1 = fmt, a2 = ap (a3, a4: unused on
      the modelled paths).  [fmt]: the format's bytes from a1 on, containing its NUL. *)
  Definition printf_core_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word)
           (fmt : list Z) (VA i : Z) (slots : list word) (args : list parg),
      SINK m st ->
      bytes_at psegs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      a0 = Z_to_bv 64 Fp ->
      rw_cells psegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
      va_area m VA slots -> 0 <= i -> args_ok m lo (bv_unsigned sp) (bv_unsigned a2) (skipn (Z.to_nat i) slots) args ->
      Forall fpcall_stmt (fp_calls (length fmt) fmt args) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (* layout: the format is static data below STATIC_SPLIT; the FILE is a static one (between the
         GOT's guard-pointer slot         and __stack_chk_guard        : stdout, stderr) or lies in
         the callers' frames between the va_list cell (a2) and the argument area VA (vsnprintf's);
         the sink's buffer likewise (static: above __stack_chk_guard and below the stack);
         a2 and VA are in the callers' frames *)
      (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) -> (0 <= BS) ->
      ((AddrU.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrU.d___stack_chk_guard) \/ (bv_unsigned a2 + 8 <= Fp /\ Fp + 232 <= VA)) ->
      ((AddrU.d___sysinfo <= B /\ B + BS <= lo) \/ (bv_unsigned a2 + 8 <= B /\ B + BS <= VA)) ->
      (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      implM psegs (printf_model OUT OUTFP fmt args) st
            (printf_core_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned a2) lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_printf_core) fc None m (seg_rom psegs)).
End Sink.

(* ================================================================= *)
(* [comment removed for export]





 *)
(* ================================================================= *)
Section Sink3.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  Definition SR3 : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS); (D, D + DS)].

  Definition sink_frame_stmt3 : Prop :=
    forall (W : list (Z * Z)) (m m' : mem) (st : St),
      SINK m st -> munch W m m' -> wmono psegs m m' ->
      Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv) W ->
      Forall (fun iv => snd iv <= B \/ B + BS <= fst iv) W ->
      Forall (fun iv => snd iv <= D \/ D + DS <= fst iv) W ->
      SINK m' st.

  Definition out_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: SR3) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at psegs m' S (zb bs).

  Definition out_stmt3 : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      SINK m st ->
      bytes_at psegs m (bv_unsigned a0) (zb bs) ->
      Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) ->
      a2 = Z_to_bv 64 Fp ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv psegs m ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) -> (D + DS <= lo \/ bv_unsigned sp <= D) ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= Fp \/ Fp + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= B \/ B + BS <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= D \/ D + DS <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implM psegs (OUT bs) st
            (out_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f___fwritex) fc None m (seg_rom psegs)).

  Definition fpcall_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: SR3) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary.

  Definition fpcall_stmt3 (c : Z * Z * Z * Z * Z) : Prop :=
    let '(y, w, p, fl, t) := c in
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      SINK m st ->
      y = bv_unsigned a1 + 2^64 * bv_unsigned a2 ->
      a0 = Z_to_bv 64 Fp -> a3 = Z_to_bv 64 w -> a4 = Z_to_bv 64 p -> a5 = Z_to_bv 64 fl -> a6 = Z_to_bv 64 t ->
      bv_unsigned a7 <> 5 ->
      (-2^31 <= w <= 1) -> (-2^31 <= p < 2^20) -> (0 <= fl < 2^32) -> (0 <= t < 256) -> Z.lor t 32 <> 97 ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FMT_FP_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv psegs m -> frm0 fc ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) -> (D + DS <= lo \/ bv_unsigned sp <= D) ->
      implM psegs (OUTFP y w p fl t) st
            (fpcall_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_fmt_fp) fc None m (seg_rom psegs)).

  (** the argument slots, with the %s strings also outside the third region *)
  Definition arg_ok3 (m : mem) (lo sp ap : Z) (slot : word) (a : parg) : Prop :=
    match a with
    | PA_s s => exists slack : list byte,
        bytes_at psegs m (bv_unsigned slot) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256) s
        /\ ((- (bv_unsigned slot + zlength s + 1)) mod 8 <= zlength slack)
        /\ 0 < bv_unsigned slot
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= ap \/ ap + 8 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 <= 2^47)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= D \/ D + DS <= bv_unsigned slot)
    | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
    | PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
    | PA_g d => bv_unsigned slot = d
    | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
    | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
    end.
  Fixpoint args_ok3 (m : mem) (lo sp ap : Z) (slots : list word) (args : list parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => arg_ok3 m lo sp ap w a /\ args_ok3 m lo sp ap slots' args'
                    end
    end.

  Definition printf_core_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (AP lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch ((lo, bv_unsigned sp) :: (AP, AP + 8) :: SR3) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells psegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX).

  (** printf_core(f, fmt, ap, nl_arg, nl_type): a0 = f, a1 = fmt, a2 = ap (a3, a4: unused on
      the modelled paths).  [fmt]: the format's bytes from a1 on, containing its NUL. *)
  Definition printf_core_stmt3 : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word)
           (fmt : list Z) (VA i : Z) (slots : list word) (args : list parg),
      SINK m st ->
      bytes_at psegs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      a0 = Z_to_bv 64 Fp ->
      rw_cells psegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
      va_area m VA slots -> 0 <= i -> args_ok3 m lo (bv_unsigned sp) (bv_unsigned a2) (skipn (Z.to_nat i) slots) args ->
      Forall fpcall_stmt3 (fp_calls (length fmt) fmt args) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      (* layout: the format is static data below STATIC_SPLIT; the FILE is a static one (between the
         GOT's guard-pointer slot         and __stack_chk_guard        : stdout, stderr) or lies in
         the callers' frames between the va_list cell (a2) and the argument area VA (vsnprintf's);
         the sink's buffer likewise (static: above __stack_chk_guard and below the stack);
         a2 and VA are in the callers' frames *)
      (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) -> (0 <= BS) ->
      ((AddrU.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrU.d___stack_chk_guard) \/ (bv_unsigned a2 + 8 <= Fp /\ Fp + 232 <= VA)) ->
      ((AddrU.d___sysinfo <= B /\ B + BS <= lo) \/ (bv_unsigned a2 + 8 <= B /\ B + BS <= VA)) ->
      (0 <= DS) ->
      ((AddrU.d___sysinfo <= D /\ D + DS <= lo) \/ (bv_unsigned a2 + 8 <= D /\ D + DS <= VA)
        \/ (bv_unsigned a2 + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47)) ->      (* [pf] the third region: below the stack / below the va area / above it *)
      (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      implM psegs (printf_model OUT OUTFP fmt args) st
            (printf_core_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned a2) lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_printf_core) fc None m (seg_rom psegs)).
End Sink3.

(** *** the bridges: a two-region sink is a three-region sink with D := B, DS := BS *)
Section Bridge.
  Context {St : Type}.
  Variables (Fp B BS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.


  Lemma sink_frame_3of2 : sink_frame_stmt Fp B BS SINK -> sink_frame_stmt3 Fp B BS B BS SINK.
  Proof. intros H W m m' st HS MU WM F1 F2 F3. exact (H W m m' st HS MU WM F1 F2). Qed.

  Lemma out_3of2 : out_stmt Fp B BS SINK TOPOK OUT -> out_stmt3 Fp B BS B BS SINK TOPOK OUT.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_iface ()) [] "#+irp%1p%2p%3p'2p'3g0000p,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,3OUTO7g001GS10g001jS11g002HS12Q!s%1g002mS13O1O1O1S14!s,%5O1S16O1S17O1S18Q!s%|g003RQ!tn$4>S19!te$!t]$S1:O1Q18O2Q10Q11Q15O1!s8$g004c!s;'!u$$O1pB1000S1;!vA$g005Eg005eS1<O1Q1<Q18!vH&f4f3O2g006CS1=g007HS1>f5g008PS1?Q17fM!sG$9:S1@f3O1O4g00:E!sm$<g00:fS1Ag00;AS1Bg00;]f0!sX$<;S1Cf0g00<WS1D!w,'6!tr%O2O2i201cpB0120f4O3Q1Cg00=5S1EQ1<f5!sl$>=S1FQ!se&!v&&G!s6$9!s%-!s?&H!t&,g00>ZS1IQ18fOg00?4S1JQ17Q!t'%6O2O2O3Q!sG&Q!sB$!yc$O2O3g00?ZS1KQ1>f:f7Q!v#%ZO2O4Q1Bf8g00@\!s<&[!t:$A9O2O2Q!ux$BQf9O2Q1C!sH&]O2S1LQ1FQ!u03:O1S1M!u''S1NO2!zz'!sb&^O2S1OO1g00CdS1Pf?f;!t?$E5S1QQ1>f@!s5$F9S1R!tM%FSS1S!uA$Q!w<,2Q!ye&!vA'!tB+Tf>!u/$!t?&aO2S1U!v$'2Q!s|$Q1S!|r+O2S1Vf?!sZ/bO2p,1B!sV/Vf@!sH/c!sH5S!sA&\O2S1W!w]&!sH$fA!sa/dO2S1XQ1W!sc2L!sY&CO2O2!t~&!sB$TQ1L!sR2O!sR&D!sR%1B!sQ&VQ1O!tb7_O2S1Y!s[&E!s[5Y!x[&!sX,`O2!sU&F!sB%N!w]$G!#4T$Q1>g00H:S1Z!#4B$fGO1fHg00HZS1[!#4x<fjfifhfgfcfbfYfXfWfVfUfTfSfRfQfPfKfJQ1UfGfFfEfIOLg00J1S1\!sy8!t&aNg00KIS1]g00LKS1^!sg+ffefd!sm$af`f_f^f]f\f[fZ!s}8OfNfMfLOOfK!},%!ze-9!s+'9!s2-2!s;-2Q!|>+!s$;2fJg00MMQ18O1S1_fIg00MoS1`Q1>O1O7fk!u0afKfJfIfH!v8&DfCfBfAf@f?f>f=f<f;f:f9f8f7f5f4f3f1f0OiQ1ZQ1Z!#78&O8S1aQ!xi@nfmflfk!tt$!td7OfN!z;&eO2S1b!te&Mf2!t?$OQ!xtIo!t7&hfg!uu8PfO!t5&fO2!us&Nf3f2f1OQ!#9`$i213ms'pB1121i222!s2&2f!{e'!uaB!u_%j!wU$!wE7NfMQ1X!w<&Lg00P?S1c!u]%g00P_S1d!#<4&!s/~!s/I;!s%$AQ1IQ1afAQ1]Q1^f~f}f|f{!y:&wfv!y>06f5!u{+!zX/4!w/&Of_g00Q9S1ef~O1f^Q1_f0Q!{9+O3Q1Ag00R?S1fg00SCS1gg00Sc!#=>$O2S1hg00TCS1i!s9%fZ!xE&}O2S1jO4g00Tc!wf1O3S1kO3f]f0!t0'V4S1lQ1>!s:+Q!#9}$0O2S1m!s6$K!s6$fZQ1jO4Q1A!xT'0fBO2!sH$Pf0fYO2Q1=!sQ$!tW&uO2Q1@f[O1O4O2!s$/i232m'pB0123O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O2i2?2a0!s4$?O2i2@2t!sP%@O2i2A2t!sP%AO2i2B2t!sP%BQ!z{~!z{aB!z{%p+01@!{$&!z~%xfw!z~4n!{$6!z~,`Q1e!sn$O1f_!z|7Q1fQ1gQ1hQ!z`+[!y/&~O2S1n!z`$W8!#4}9O5S1oO3f^!zU+!zd$!s5,!zZ0[Q1n!zZ2C!zZ-Z!zZ4v!zZ%\!zZ5!zT'!zN'!zH'!zB'!z<'!z6'!z0'!z&'!y|'!yv'!yp'!yj'!yd'!y^'!yX'!yR%O2f0!xij!yPpC!yP,A!yU,!yS%yfx!yS4o!yU6!yS,a!yS&AO1f`!ySJ!#Hn%!z2%2S1pO4Q1kO3f_!y81_!y89\Q!sX%!y8-D!y8-[!y84w!y8%]!y8~!y8R!y'~!y'YD!y',B!y00@!y-$zfy!y-4p!y06!y-,b!y-&BO1fa!y-J]!y-,AO2S1q!y-'`!y-1`!y-9]Q!sX%!y--E!y--\!y-4x!y-%^!y-~!y-P!y+~!y+K!y5:F!y5,Dp+01C!y?,!#3@%|f{!y84rfq!y<4!y8,d!y8&DO1fc!y8J_!y8,CO2S1rO4S1sQ1oO3fb!y;1b!y;9_Q1r!y;2G!y;-^!y;4z!y;%`!y;1S1tO!#9X~!#9X~!#9Xl!y;MB!y;~!y;'s!#33$!xg&!wf~!wf=!wQ~!wQPG!wQ,E!wV2fCf?f=f}f|!wQ4s!wS6!wQ,e!wQ&EO1fd!}fJ`!}f,DO2S1u!#7x&c!}c1c!}c9`Q!sX%!}c-H!}c-_!}c4{!}c%a!#7x~!#7xF!xv~!xvB!y0CJ!y0,Hp+01Gp+01F!xF$!#7p$p!#><+!y63vfuft!y<2!y6,h!y6&HO1fg!y6Jc!y6,GO2S1vO4S1w!#7v$f!y91f!y99cQ1v!y92K!y9-b!y9/nQ1@fd!#7o2x!#7o~!#7o~!#7od!y11I!y1,!y+-!}r$fEfA!y1%@f~!y-4!y+5l!y--g!y-&GO1ff!y-Jb!y-,FO2S1y!#3>&e!y'1e!y'9bQ!sX%!y'-J!y'-a!y'/jQ1@fc!#37~!#37@!xc~!xcG!~n?FfBf>!~n~!~n,w!xL%!~B&!}H~!}H3!wD~!wD9!w_LN!w_,Lp+01Kp+01Jp+01I!#7O+!}T&!w_3zfyfxfw!wg0!w_,l!w_&LO1fk!}GJg!}G,KO2S1zO4!#7L$j!}G1j!}G9gQ!sX%!}G-O!}G-f!}G/rQ1@fh!#Zl~!#Zl~!#Zli!xz1L!xz,!xp%p!}e+fHfDf@p!#Ce+!xz3!xv3pfo!xz-j!xz&JO1fi!xzJe!xz,IO2S1{!#7C&h!xz1h!xz9eQ!sX%!xz-M!xz-d!xz/qQ1@ff!xz~!xz:!xU~!xU>M!xU,K!xZ2fIfEfAp!#IA'f=!xU2!~O5p!xU-k!xU&KO1fj!xUJf!xU,JO2S1|!xU'i!xU1i!xU9fQ!sX%!xU-N!xU-e!#I22!z|$!#I5$g!x_~!x_8!x]~!x]0!y%UR!y%,Pp+01Op+01Np+01M!#8T+!y9&!~X3!#u-&!#8\-!y%,p!y%&PO1fo!y%Jk!wq,OO2S1}O4S1~!#8W$n!y+1n!y+9kQ1}!y+2S!y+-j!y+/vQ1@fl!#H}120O!#8Z~!#8Z~!#8ZQ!xw1O!xw,Mp!#>R0fKfGfCp!#O--!xw1{!#>O5!xw,m!xw&MO1fl!xwJh!xw,LO2S21!~z'k!xt1k!xt9hQ!sX%!xt-P!xt-g!xt/uQ1@fi!~p~!~p2!xD~!xD5P!xD,N!xI2fLfHfDp!#Ha'f@f<!xD0|!xF6!xD,n!xD&NO1fm!xDJi!xD,MO2S22!xD'l!xD1l!xD9iQ!sX%!xD-Q!xD-h!#8@6E!#8@$j!xN~!xN0!xL~!xybV!xy,Tp+01Sp+01Rp+01Q!#88+!y6%!#882p!#eC0p!#~R,!y9%!y,,t!y,&TO1fs!y,Jo!wu,SO2S23O4S2!#Iu%r!y01r!y09oQ23!y02W!y0-n!y0/zQ1@fp!#8D25O!#8D~!#8D~!#8DH!#>4LNfJfFp!#>4+Bf>!#>4y~!~[%!#=`$!#<fx!vk~!vk+S!vk,Q!vp2fOfKfGp!#S_+Cf?f;!|g1@!vp6!vn,q!vn&QO1fp!|^Jl!|^,PO2S26!#6e&o!|[1o!|[9lQ!sX%!|[-T!|[-k!#6e6H!#6e$m!#6e~012<!x>y!xtgZ!xt,Xp+01Wp+01Vp+01U!#6]+!y6%!#6]6!#d?2p!#6q:!y1,x!y1&XO1fw!y1Js!wy,WO2S27!#Y]&v!y11v!y19sQ!sX%!y1-[!y1-r!y1/}Q1@ft!#Y]~!#Y]~!#Y]N!xw1U!xw,!#<Q,!xg%QfMfIp!#Ba+EfAf=!xw1!#<Q:x!xh-s!xh&SO1fr!xhJn!xh,RO2S28!~s'q!xh1q!xh9nQ!sX%!xh-V!xh-m!xh/|Q1@fo!xh}!x'~!#A[>RfNfJp!#A[+F!#;a%!#A[~Q2!wl&!#A/$!#@5n!vdp!wKp^!wK,\p+01[p+01Zp+01Y!#6I+U!v_$!#6I6!#]q2p!#6]?!w]-|!w]&\O1f{!|eJw!|e,[O2S29O4S2:!#6R$z!|h1z!|h9wQ29!|h2_!|h-v!|h-23Q1@fx!#F:2;!#6U~!#6U~!#6U7!xz1X!xz,V!xe,p+01SfTfPfLp!#BK+HfDf@f<!xz/!#<;A|f{!xn-v!xn&VO1fu!xnJq!xn,UO2S2<!#6U&t!xk1t!xk9qQ!sX%!xk-Y!xk-p!xk/2Q1@fr!#6Ut!w{uY!w{,W!x$2fUfQfMp!#GM'!#hF$f=f9!w{,!#A=F|!w~-w!w~&WO1fv!w~Jr!w~,VO2S2=!w~'u!w~1u!w~9rQ!sX%!w~-Z!w~-q!#GJ6N!#GJ$s!x0s!x-g!s/k!xv1b!xv,`p+01_p+0!s5%]!#7o+Yp+01X!#7o6!#QL,p!#zD5p!#8'0!y#,p+01A!y&&`O1p+01@!y,J{!wu,_O2S2>O4S2?!#7u$~!y01~!y09{Q2>!y02c!y0-z!~0/7Q1@f|!#7u2@O!#7u~!#7u~!#7u,!xw1[!xw,!x]%p!~y+fWfSf!wy$!#BE%KfG!#S,%!xw+!#=YAp!~y/!~u,y!xq&YO1fx!xnJt!xn,XO2S2A!~u'w!xk1w!xk9tQ!sX%!xk-\!xk-s!xk/6Q1@fu!~km!wsl\!ws,!#BS$p!wx+fXfTfPp!#G?'!#gj$!#<c%!ws&!#BSFp!wx,!wv,z!wv&ZO1fy!wvJu!wv,YO2S2B!wv'x!wv1x!wv9uQ!sX%!wv-]!wv-t!#7m6Q!#7m$v!x$k!w~^!s/t!xw1f!xw,dp+01cp+01bp+01a!#7e+]p+01\!#7e6!#R\2p!#7y?!#7e0E!xz&d!#7e$D!x}Ip!#88$!wp'cO2S2C!#X0%p+01C!y'0!s81!y-/!sn%!sa%!y1-g!y1-~!~%/9Q1@p!$bB$!#X<~!#X<~!#X<1!#NOLZfVf!xS$!#Cf%NfJ!#Rx'!#NO~!#NO12:!~V%!#M{$!#M%X!vEc_!vE,!{|%p!vJ+f[fWf!{w$!#aI%O!#;-/!vE$!#@nAp!vJ1!vE-}!vE&]O1f|!#67Ix!|5,\O2S2D!#67&{!#670{!#678xQ!sX%!|+-`!|+-w!#676T!#67$y!|3c!wmU!s/}!xo1j!xo,hp+01gp+01fp+01e!#6/+ap+01`!#6/6!#MB2p!#6C?!#6/0I!xr&h!#6/$H!#6/LD!wh,gO2S2EO4S2F!#62'G!#623G!#62;DQ2E!y+2k!y+,p+01C!#65->!#65%E!#G$2G!#68~!#68x!xw1a!xw,!#Lb,p+01\f]fYf!xN$!#B1%QfM!#Rc,!xw$!#LbK!v\$!xw1@!xw&_O1f~!~kJz!xq,^O2S2H!~k'}!~k1}!~k9zQ!sX%!xe-b!~k-y!xb/=Q1@f{!~a]!wWZ!#Q@>^fZf!}+$!#Q@%R!#:b0p!#Q@~!#Q@32?!w@%!#Pl$!#OrN!#4kT!s/}!wC1n!wC,lp+01kp+01jp+01i!#5m+!#Cu$!#5m6!#?T,p!#v\5p!#6%0!wC1M!wC&l!wC%L!#5mLH!{z,kO2S2IO4S2J!#5m'K!#5m3K!#5m;HQ2I!|-2o!#5m0G!|1/C!#5m%I!#5m2K!#5m~!#5mo!xn1d!xn,!#J\$p!}=+f`f\f!x@$!#A^%TfP!#Pc-p!#J\Ip!$--+!xn0C!xn&b!xn%B!#5gI}!xk,aO2S2L!#5g%p+01A!xh4A!#5m8}Q!s^%!xe-e!#5m,|!xb/BQ1@f~!#5mT!wOQe!wO,!#O2,p+01`faf]f!|n$!#F4$!#e~$!#:7+p!#O2Np+01If5!wO/D!wO&c!wO%C!wOJ~!wO,bO2S2M!wO-B!wO4B!wO9~Q!s^%!wO-f!wO-}!#F'6ZO2!}=&@!w\S!#6?f!s/k!xn1r!xn+20p+01op+01np+01m!#7/+ip+01h!#7/6!#@Y2p!#7C?!}?1Q!xn%20!xn%P!#7/LL!w[,oO2S2N!#U#,O!xq4O!#7+;LQ!sa%!xt-s!#7+0K!}H/E!xm&M!#U&~!#U&t!x_1g!~O,!#<N$p!~Y+fcf_f!x+$!#A=%WfS!#QL-p!#KHDp!$J/17!x_/F!~O&e!x_%E!x_MA!x_,dO2S2O!~R-D!x_4D!x_<AQ!sa%!x_-h!x_1@!x_/D!x_&B!x_M!wJHh!wJ,!#Oq$p!wO+fdf`f!|U$!|i%!#e5$!#;F+p!#OqIp!$,k+8f4!wJ,G!wJ&f!wJ%F!wJMB!wJ,eO2S2P!wJ-E!wJ4E!wJ<BQ!sa%!wJ-i!wJ1A!#6|6]!#6|'C!wTK!#6>x!s/Y!xo1v!#6t+4p+023p+022p+021!#6t+mp+01l!#6t6!#=@2p!#70?!#6t0U!#6t%4!xo%T!xoMP!wS+23O2S2Q!#6t,S!xo4S!xo<PQ!sa%!xo-w!xo1O!};/I!xe&Q!#6t~!#6tk!#[DLffbf!s@$!#BL%ZfV!#Pv-p!#[DT:f6!#[DZ2F!~&+!#Zj$!#Yg8!ub?k!ub,!#>n$p!ug+fgfcf!z_$!#mA%[!#9Q0p!#O&Dp!ug1f;f7f3!ub'J!ub&i!ub%I!{:ME!#3g+hO2S2R!#5',H!{:4H!{:<EQ!sa%!{:-l!{:1D!#5'6`!#5''F!{DC!#4W~!#4W-!s/G!xg1z!#4{+8p+027p+026p+025!#4{'21p+020!#4{6!{z-p!#s]5p!#570!#4{0Y!#4{%8!xg%X!xgMT!#4{+7O2S2SO4S2T!#4~'W!xj4W!xj<TQ2S!xj2{!xj1S!#4~-N!x`&U!x`3S2U!}$5!s-$!#5%~!#5%;!xS1m!~<,!#ZJ,p+01hfifef!wn$!#@Q%]fY!#P:-p!#ZJNp+01Q!#c}$!xS'L!~<&k!xS%K!xSMG!|x,jO2S2V!~<-J!xP4J!xP<GQ!sa%!xP-n!xP1F!xP/M!xP&H!~2=!w$6!#^Q>jfff!{u$!#^Q%^!#8|0p!#^QT!#w2$2!#^QV2J!vc+!#]w$!#\t-!#4C~!#4C@!#4UB~!#4U+<p+02;p+02:p+029!#4U+5p+024!#4U6!{\3p!#4i?!#4U0]!#4U%<!v~%\!{$MX!#4U+;O2S2W!#BR,[!{$4[!{$<XQ!sa%!{$,p!#L[&!{',W!{'/Q!{'&Y!#4U4X!{-,!s-$!#4U~!#4U=!xJ-p!|J,!#Wb$p!|T+flfhf!w`$!#?r%`f\!#Mk-p!#WbIp!$$^+!$4J$4!xJ%O!|J&n!xJ%N!xJMJ!#4L+mO2S2Y!#4L,M!xJ4M!xJ<JQ!sa%!#4L,q!xG1I!xG/P!xG&K!#4L4!vo,q!vo,!#[X,p+01lfmfif!#E1$p+01g!#a]$!#8?+p!#[XNp+01U!#u>&!vo%P!vo&o!vo%OQ1_f1!voHK!vo,nO2S2Z!vo-Nf1!vo2!s8,QQ1>f1!uu&!vv$!#9_%!sh%!vv+1!$bl$!vv$!sH$J!vv+1!tI,f!#CZ'L!w$3!#5s~!#5s_p!#eV$!#5v&@p+02?p+02>p+02=!#5v+9p+028!#5v6!y=3p!#62?!#5v0!%p_%2@!xa%`!|RM!%pe+2?O2S2[!#5v,_!|R4_!|R<\Q!sa%!#5v0D!|U1!%pt-2S!xS&!%pp3S2\!#5v~!#5vL!~#$s!xD,!#HQ$p!wr+fofkfg!wi,!#a5$!#NX+p!#VYDp!$CR1!$4'%!xD%R!xD&1!xD%QQ1_f3!xD/g00XJQ1!$%P+!#XQ%!tv,fpflf!yM$!ya%!#^\$!#7e+p!#XQI!tv,!#sL&!tq%S!tq&2!tq%RQ1_f4!tq,!tj$!z8:O!z8,!xc$]!#3s,Rf5O3S2^!z;0!s;$!#3v+5!#3v-!$QR$Q!sk%!zB+5!$`8$!z?$!$+3$!z?+5Q2V!z?&P!#xb2_!#3o~!#3oa!&3G&p+02Dp+02Cp+02Bp+02A!#3l+!s'$<!#3l5!#^g-p!#nq5p!#4$0!#3l0!%fK%2D!x[%!%fN2S2`!#3o=!%fT+2CO2S2a!#3o,c!#3o3c!#3o;`Q!sa%!#3o0H!#3o0!%fc-2W!xV&!%f_3S2b!#3o~!#3oH!&;y$!s4$1!v[<N!v[,1O2S2c!|:-Q!&MB$!v[-!s8,!|7$4!|7/4!su%!sh%!vb+4!&6k$!v_$!sH$M!v_+4!#=/+i!#=/'O!#=/4AQ2^Q2_!|G~!|Ga!|E=p+01Cf~fz!|H-vfrfn!#PD$f^fZ!|HV!#Pl%!|H=F!|H/dQ!|K$!zO~!zOLf0!zB9Q!zB,4O2S2e!zB-Tf7!zB2Uf8!zB/8!zB/8p!#8y$!su'5O2S2f!zO08!$:@$!zO$!$-/$!zO+8Q2Y!zE&S!zE1g00XhS2g!yXm!z?yGp+02Fp+02E!zN'!$>u$Bf}p!#Dl'fyfufq!#JK$faf]p!#aK'p!#o\5!zQ7!#Js&!zB%!%e1%2G!zB%gQ1_fI!#=A-!tm;!#9M+!tg&!#9M5!tgR!#9M/!tg7!#F;H!%rh+2FO2S2h!#9J,f!#9J3f!#9J;cQ!sa%!#9J0K!#9J0!%rt/!tE'>O2S2i!zM&d!#po~!#poVfuQ!{t~!{tJ!{k:!{f12Cp!$SQ&Af|p!#MT'fxft!#FB$!#}n'!y}Mp+01l!#Fj&!z&%!%s^%2F!z&%fQ1_fH!{k7!tm8!{n'!tj&!{n6!tjR!{n0!tj7!{nI!%uP+2EO2S2j!{n-e!{n4e!{n<bQ2j!{n5J!{n1a!{n7=O2S2k!{n&c!{n~!{nPfq!{f~!{fB!{]:!yi12Bp!$\'&@f{p!#V-+wfs!#Pl$!$2q'!ylMp+01k!#Q<&!yq%f!yq&E!yq%eQ1_fG!{]7!tm>=!tm-!{`6!tmR!{`0!tm7!{`Ia!zA,DO2S2l!{`-d!{`4d!{`<aQ!sa%!{`1I!{`1`!{`7<O2S2m!{`&b!{`~!{`Hfm!{X~!{X9!{O12d!#H7P!#QY~!#QY4!#H1~!#H13fi!wR~!wR0!#3r9!wA12!z`$Bf}fyp!#qy'!#E90fY!wAPp+01i!#i-&!wF%!&Aq%2C!wF%cQ1_fE!#3o6!tjI!y24!tjR!y20!tj7!#3lH!&Ix+2BO2S2n!#3l,b!#3l3b!#3l;_Q2n!#3l4G!#3l0^!#3l6:O2S2o!#3l%`!#3l~!#3l6fe!{0~!{#>!y612?p!#DM$fxp!#yu'!#DM0fX!y6Pp+01h!#d9&!y;%c!y;&B!y;%bQ1_fD!{#7!tjK!{#2!tjR!{#0!tj7!{#I^!y`,AO2S2p!{#-a!{#4a!{#<^Q2p!{#5F!{#1]!{#79O2S2q!{#&_!{#~!{#0fa!zwy!zn:!x}12!vk$@f{fwp!$%`+!#C^/fW!x}Pp+01g!#mt&!y&%!&^1%2A!y&%aQ1_fC!zn7!tjM!zn0!tjR!zn0!tj7!znI!&_{+2@O2S2r!zn-`!zn4`!zn<]Q2r!zn5E!zn1\!zn78O2S2s!zn&!&`;~!zn$f]!zfp!z]:!xl12=f~fzfvp!#z4+!#cz/!$q6$!xiLp+01f!$5h&!xn%!#z46B!zZ7!tgL!#{u~!#{u/!#yylfY!xIg!x@:!vR-p+02<f}fyfup!$D7'!#Cc0!${%$!vRLp+01e!$,k&!vW%!&w\%2?!vW%_Q1_fA!x@7!tgN!x@+!tgR!x@0!tg7!#3qH[Q2i!#3d,^!#3d3^!#3d;!sa'!#3d0C!#3d0Z!#3d66O2S2t!#3d%!&y;sfU!z1^!z$:!x:-p+02;f|fxftp!$K4'!#Bd0fTp!x:Op+01d!$8^&!x?%_!x?&>!x?%^Q1_f@!z$7!tgP!z$&!tgR!z$0!tg7!z$IZQ2k!z$-]!z$4]!z$<!sa'!z$1B!z$1!'/h-2f!ys&[!yskfQ!ykU!yb:!wt-p+02:f{fwfsp!$Qk+!#AX/!%<Q$!wtLp+01c!$X$&!wy%^!wy&=!wy%]Q1_f?!yb7!tgR5!tgV!yb0!tg7!ybIYQ2m!yb-\!yb4\!yb<!sa'!yb1A!yb1X!yb/e!yb&Z!ybcfM!yZL!yQ:!wc-p+029fzfvfrp!$JW+!#@O/!%FC$!wcLp+01b!$O9&!wh%!$JW6>!yQ7!tg~!tg'!$L@Q!$JDLfI!w]C!wT:!uf-p+028!#zQ$p!#g4'!#?c0fQ!ufPp+01a!$Wi&!uk%\!uk&;!uk%[Q1_f=!wT7!tg~!tg,!wT-!tg7!~#IWQ2o!~#-Z!~#4Z!~#<!sa'!$K=,~!}|1V!}|/]!}|&X!}|SfE!y5:!y+:!w>-p+027!#wj$p!#fX'!#>g0!%\i$!w>Lp+01`!$w4&!wC%[!wC&:!wC%ZQ1_f<!y+7!tg~!tg/!y++!tg7!y+IVQ2q!y+-Y!y+4Y!y+<!sa'!y+-}!y+1U!y+/c!y+&W!y+KfA!x|1!xs:!w,-p+026!#u$$p!#fA'!#=x0!%gS$!w,Lp+01_!$nz&!w2%Z!w2&9!w2%YQ1_f;!xs7!tg~!tg11!tg=!xsIUQ2sO4S2u!xv+X!xv4X!xv<!sd%!xv0|!xv1T!#K`60O2S2v!y'&V!y'Cf=!x{$!xr:!$nK3vfrfnp!#d4'!#;X0fNp!w+Op+01^!$wR&OOS2wp!$nN9:!xu1!sO=!#<-1!$l{'f9g00YBS2x!uX3!uS-p+024!#p]$p!#^v'!#9\0!%{j$!uSLp+01]!%=D&!yc%X!u+&7!u+%WQ1_f9!u+,S2yQ2y!yi>SQ2tO4S2z!yi$S2{p+01Vf9O3S2|!yo0!s;$!s8$QQ1>!'hO$!yv'9!sq,!yv-9!%u^$!yv$!%?A$!yv+9Q2Z!yi&T!$MC2}O2g00Y]Q1aQ2yO2Q2xQ2|Q2}g00Z7!u:&2zQ1kO3S2~Q!u&+!'mE$[BS30!sL'T!ui3!'i+$TO4S31!sB41BQ1VO4S32!sA&32g00\HQ1hO1O3S33O!s$$!'n>%\hS34!}0/;O3S35!vB,;!vB/;p!}:7;!}:-!%74$!vB+;Q!},9!'Xu$]ES36!s_$B!t#$!$^l$Cf1Q2s!sN$1Q1AQ!sI+,2Fp!sI,1T!sI71B!sH-V!sH%g00]^S37!tI&!uT/<!uT/!#:C/!uT+<!#9`,!#4p$!uT+<!#9`9Q34Q!uO/Wf3!tb%3Q2o!tb%S38!uR5!sL+!uR'S39!uU4!sK,!uU&S3:!sK$:Q37O2S3;!w#&Q!t1&9Q!s9&!tA74!st%4!vm=!sH,!t>+<!sK$<Q!vq,4!vn&?O2S3=!vq,?p!#NZ6!#s]$!vt+!%'/$!vt+?!#NZ7!tf0+01Y!$X9$Cf5Q2mO!yC:!sI+!uT<!sH,!uT&!uK-!u>-!t\%!#WV2!s<$!#WV+!s5$!#WV+@!#WV7!y20!ts$7!tQ%7!xd->!tv4!sK,!wL+?!sK$?!xd&@!vA5[!s\,2i!uv->Q3@!tY%!t658!sX%8!t6-A!sK$A!v7&!xZ$!v2$Cp!#nJ'S3B!v5-!$>U$!v5+!s5$!#nM+CQ!#n@4!u03]!'xj%f9Q2r!xK;!sI+!xK<!sH,!xK5!u#/!$K2$!u#+!$qs$!u#+DQ!#x14!x411B!#5}$Cf;!vV-C!t^$C!wf&D!uZ3_!sZ,2n!uZ;!s},!uZ'3D!tN%C!ud4<!sR%<!ud1Q34!u]'Gp!$7d$S3E!u`&!$ec$!u`+GQ!$7Z2!u'3af=!t4%=Q2l!u';!sI+!w_<!sH,!w_5!tj'!$e\$!tj+HQ!$B$2!wJ4?!s|%?!wJ-FQ37!u:3c!sO,2h!u:;!sr,!u:/F!tv-!t%$34Q1PfKp+!%Ix$3G!t|&KQ2r!t|&fO!&qW$!tR0e!'}U$Cf!%Ja+2HO2S3H!t_;!sV,!vs;!sH,!vs5!tf'LQ2p!tf&gO!+,|$^:S3I!'~R$!s=%2S3JQ!%G~,2JO2S3K!tU$O2S3L!uC3g!'g=$CfCQ3K!u6;!sI+!u6<!sH,!u65JQ!tr&Vp+!%;Z$3M!tr0KO2S3Np,1BO2S3O!tq3h!'bv$CfDQ3N!tq;!sI+!tq<!sH,!tq5M!tq0iO2S3P!tq0LO2S3Q!tq'R!tq3i!'^a$CfEQ3Q!tq;!sI+!tq<!sH,!tq5P!tq'SQ2j!+&h$p+01kO2O2p+!%4<$3S!u'0MO2S3TQ2!sA$U!u&3jfF!t=%FQ3T!u&;!sI+!u&<!sH,!u&5S!u&-h!u&,l!u&$!zQ'V!+-R%2!y0$W!tu3k!'\G$Cf!%6x+2!xt%!u#8!sS,!u#;!sH,!u#5V!u#,!t;+GO2S3X!u4,m!u4%!xx%Y!+/W%3XO2S3Z!u33l!'So$Cf!%lV+2O!u3=!sS,!u3;!sH,!u35Y!u3,3H!t~,n!t~/[!t~'HO2S3\!t~3mfI!t/%I!t~,P!t~=!sS,!t~;!sH,!t~5[p,5OUTFP!xy%!+<f$!s%&g00^V!+&9%<O2S3]!+=I%3^!s/'_!s/'`!s/%f0!sn'3`!s2-_!s2-^!s2-]!ui%23fOO2S3aQ1Cf!%QE,WO2O2S3bfMQ2x!sQ&5!&}_$Cf!$g_,XO2O!+,e$4O1i2C3H19pB012Ci2D3H18!s3$DQ3aQ3bg00_WS3c!$p0&1000!vk+PO2S3d!t,&TO2S3efJ!tK&!sG$R!tK%R!sD$!tA'!t:'E2H!#Ur$EQ3dQ3eQ!t461BfQO2S3f!sm&VO2S3gfG!t3'1BfSO2S3hQ1CfS!sF&i!t83F2H!s2%FQ3fQ3g!t8:RO2S3jQ3ifD!t--!uN$kQ1CfT!t-&l!t-3G2H!+$5$GQ!sf$!t-32x!zq/27!'5P$!u#$!w['Z!yy%S3mO1S3n!zw5!sY,!zw$S3oO1S3p!sO,3hQ3iO2S3qO1S3r!#D6%sO2Q3mQ34!tJ&8!uF%t!uF&!tM'[!{F%cQ!s@%U!s@,\!yD$6f1O1Q1CfV!s@,]!sZ&!{2'!sI$3cg00`4S3uQ3cf0O2S3vpB212Di2H2H7!s2$Hi2I3H2!$vo$I!vd%f0O!vb%HQ3ne!vQ$pQ3sQ3o!u3&!u|$!u3$w!u3&T!u%&w!u%&TO2f5!tw-T!tm7Q!t^&E!tX%!tQ;p!tQ%rQ37Q3qQ34Q3kQ3l!sg$k!t>&VO2f4!t>-V!t>/4f2!s?%W!s?21!s?$3cf1f3!t`&!vJ$1O2!ta'212G!s+$F!tsAreg00`SO4O4O4!s]4E!w>'J1X!s1$Ji2K2X0!s2$K!s8%!s2/S3xi2L3H1!+0]$LQ3\Q3x!s2%p+01XO6S3yi2M3H1!+0r$MQ3ZQ3y!s2%!sI+zi2N3H1!tt%NQ3WQ3z!s2%!sI+{i2O3H1!+1D$OQ3UQ3{!s2%!sI+|i2P3H1!+1Y$PQ3RQ3|!s2%!sI+}i2Q3H1!#3K$QQ3OQ3}!s2%!sI+~i2R2H!#55$RQ3LQ3~!s2%!sH&i2S3H1!~#%Si2T2H!#5T$Tf2O5i2U3H1!zd%U!s+$Hf2!wD&Ri2V2H!u}%V!s<+T!s+$G!s6+Hi2W2H!u:%W!s<+V!s+$F!s6+Gi2X2H!v'%X!s<+W!s+$E!s6+Fi2Y2H!t\%Yf2O5Q!#`B+u!#_c&1Q!#_W$f1O2ei2Z2Ha!sW$Zi2[1!s1%[g00`oQ2~Q2{O2ef1O6f0!yY%!s$Ai2\4RES!uZ%\i2]2M!v4%]f1f0O2n201100001012!s/$!%&1%Yftf0O!vJ%Y!sR'1!sR:!s+$!+B=$2i2^1x!s}112^!sQ+i2_3t6!+99$_!tR7!sS1`3t5!sS%`!sSEa3t4!sS%a!sSEb3t3!sS%b!sSEc2b!|o%c!sREd2b!vU%d!sREe2b!y?%e!sREf2b!z,%f!sREg2b!{#%g!sREh2b!}D%h!sREi2b!}-%i!sREj2b!s2%j!sREk3t2!wS%k!sSEl3t1!sS%l!sSEm3t0!sS%m!sS=!+HpI!+J#G!+Iu'Q1cf2f1OQei2n1P!tR$n!s+$1i2o3st!te%oi2p1un0112p01010!w#%[!+Kj&Q1!+I&of!+K[P!uiQ!$+H%Q!#B#'121!+KG$!s+$[eO:i2q2D!{Z%qi2r2D!{:%ri2s2D!zr%si2t2D!zR%ti2u2D!v1%ui2v2DD!s2$vi2w2DB!s2$wi2x2DF!s2$xi2y2M!#<e$yi2z3SS!w@%zi2{2TQ!s2${i2|4SPH!sM%|i2}3GLO!s3$}i2~2!s2&~i302!#69$30i313H!+EE$31i323H!+ED$32i332L!tX$33i343RNG!s3$4i352BY!s2$5i362HS!s2$6i376canary!s6$7i382lo!s2$8i392bs!s2$9i3:2st!s2$:i3;1m!s1$;i3<2fc!s2$<i3=1!uo$3=!u%$!vk%!v}%!#43$7i3>3s!#;t$3>i3?3s!#;d$3?i3@2s9!s2$@i3A2s8!s2$Ai3B2s7!s2$Bi3C2s!sp$3Ci3D2s!t&$3Di3E2s!t<$3Ei3F2s!x%$3Fi3G2s!vD%!u|$2!#=1$!#=c$:!s+$;!s+$<!s+$!u+%>!s+$?i3H2s!tw%Hi3I2s!tv%!wl%@!s+$A!s+$Bi3J2tp!sD$Ji3K2g!s2%Ki3L2s!s2%Li3M2ra!s2$Mg00b4!{UF!+h~19ei3N1H!sj$No").
Qed.

  Lemma fpcall_3of2 : forall c, fpcall_stmt Fp B BS SINK TOPOK OUTFP c -> fpcall_stmt3 Fp B BS B BS SINK TOPOK OUTFP c.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_iface ()) [] "#,YDp%1p%2p%3p%4p'2p'3g00ScS10Q!s%'g005eS11Q11O2S12!s-&3!s-&4!s-$!sQ$4Q11g00cLS15p,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,5OUTFPf0O8g00dfS16!s\8!seB1O:pB1000f!tQ%0Q!tj$!s%$!tUNg00TCS17!u=%f1f0O4O8Q!tbXQ!sm+2f1O4!to'i201zpB112!tz$3!tz$2!tz'!t}Q!t1+!s/$3!t:+!u,h!sz,3f2O4!u:/!u5%!u;,!xh%1!s%1!u>`!s/$2!tK0!uKq!t/,4f3O4!uX?!u^,!uXx!s/$1!tX4!ue%g001GS1!s-$jS19g002HS1:Q!s%1g002mS1;O1O1O1S1<!s,%=O1S1>O1S1?O1S1@Q!s%|g003RQ!tn$4>S1A!te$!t]$S1BO1S1CQ1@O2S1DQ18Q19Q1=!sC%E!sc%4c!s>'!u1$O1!wM%S1F!w&$!v?$@!vz&!y%$2g00>ZS1GQ11f[g00FSS1Hg008PS1IQ1?fKO2S1Jg00fAg00>=S1Kg00<WS1L!tl/MQ1LQ1>O1O2Q!s_%JO2!s$$3Q1GQ1@fMg00?4S1NQ1?!x[$!sB-KQ!s=$f\O2S1OO3S1PQ!s%'g00]ES1Q!sQ$1Q1J!t8$BO1O3O1g00:fS1Rg00;AS1Sg00f^Q1KQ!t_&A!s%-!tx&T!v8%O2O1S1UfaO2S1VQ1Sfa!sX$;!sA$2Q1RQ1Vg00<;S1Wfa!sz-!yC%!wU$X!sp%S1Y!sZ+Sg00;]S1Z!t$%[Q!sd2!yc$!u^$]!sZ+!sK'!t'+>!z@'^!sJ%!us&g00g;fbQ1\O2!uU'!{#/!u['!s$-!vB%?ZS1_g007HS1`f@f>!wj&`O2O4Q1Sf?g00@\!s<&a!y,$gX!tJ%Sg00BQf@O2Q1W!sH&cO2!w'7B!u,'a!vc%!}u'!s\&dO2!t\$CdS1bfEfB!t6$E5S1cQ1`fF!s5$hkS1dfH!sO$F9S1eQ1SQ1H!yH$!v@-:!us'T!ue02S1ffF!u,$!tC&hO2!z+'2Q!st,!#3n%O2S1gfG!sW/iO2p,1B!sV/gfH!sH/j!sH,g00G0!|j&`Q11!#<8'rfqfpfofnO5fJg00ikS1h!#5?<flfkfjfifefdf[fZfYfXfWfVfUfTfSfRfMfIfHfKOIg00kES1i!#7eE!s{LKg00KIS1jg00LKS1k!s`+hfgff!sf$cfbfaf`f_f^f]f\!sv8QfPfOfNOOfM!~/%!ww4A!s21!s5+a!zu2!xB0fLg00MMQ1@O1S1lfKg00MoS1mQ1`O1O7fm!t~afMfLfKfJ!v+$GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f0Ol!xb$2Stg00O8S1nQ!xT@ofn!t{$hfg!te8P!tW$Nf2f1f0OLS1og00P_S1p!#8q&!s/~!s/@D!s%$pQ1E!s%$pQ1F!s%$RQ1GQ1nfBQ1jQ1kp+01Bp+01Ap+01@f~!v`&zfy!#81%DO2!vn2p!v5+!x2,!w&&OOf2g00Q9S1q!t%$O1f1Q1lf0Q!xl+O3Q1Rg00R?S1rg00SCS1sQ12!#>O+^!}n%!te$O2S1tO4g00Tc!wj1O3S1uO3f`f0!sy'V4S1vQ1`!s:+Q!#4X$0O2S1w!s6$df1O1!s0$8Q1CO1S1x!#7U'!tE$Cf0!#7S%X!#75$S1y!#;<$g00l`S1zf4f1O2S1{Q1zfdf1O2O3!#Fc&11kpB112!t1%_!tK$f^Q1tO4Q1R!ym'0fCO2Q1bf0f]!#<d%!s$-i222m'pB012!s4$33fc!s5%3O2i242Ft!s4$4O2i252t6!s4$5O2i262t5!s4$6O2i272t4!s4$7O2i282t3!s4$8O2i292a7!s4$9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a!sl%=O2i2>2a2!s4$>O2i2?2a1!s4$?O2i2@2t!sB%@O2i2A2t!sB%AO2i2B2t0!s4$B!|0~!|0B!|9LC!|9,C!|>3!|<%{fz!|<&E!|<4q!|>6!|<-Q!|7%C!|7;Q1rQ!|,2_!|,,BO2S1|!|,$W8!#9S9O5S1}O3fa!{z+!|1$!s5,!|#3xQ!{X'Q!{J%e!{J/!{E5_Q1|!{E2D!{E'^!{E5!xf$!s-'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=O!zN+!s-$?O!zB+!s-$A!s-&BO2f0!yVj!z4yD!z4,D!z92!z4&|f{!z4&F!z44r!z66!z45D!z4N`!z4,CO2S1~O4Q1uO3fb!yn1b!ynMf!ynA`Q!t3%!yn-E!yn'_!yn~!ynZ!ya~!yabE!ya,E!yf2fA!ya$}f|!ya&G!ya4s!yc6!ya5E!yaNa!ya,DO2S20!ya'c!ya1c!yaMg!yaAaQ!t3%!ya-F!ya'`!ya~!yaX!y_~!y_B!yhLG!yh,Gp+01F!yr,!#4K$p!#D|$!yk&IO2S21!yn2uft!yr4!yn5G!ynNc!yn,FO2S22O4S23Q1}O3fe!yq1e!yqMi!yqAcQ22!yq2H!yq'b!ym1S24O!#;G~!#;G~!#;Gk!yq_C!yq/!yg}23!#4=$!y;%!w{~!w{F!wf~!wfYH!wf,H!wk2fDf@!wf%!#GD$!~\&J!#9I3v!wr6!wp5H!~YNd!~Y,GO2S25!#9I&f!~V1f!~VMj!~VAdQ!t3%!~V-I!~V'c!#9I~!#9IN!yT~!yT9!yfUK!yf,Kp+01Jp+01I!xn$!#9A+!#@@$!yf&MO2S26!yi2yfxfw!yo2!yi5K!yiNg!yi,JO2S27O4S28!#9D$i!yl1i!ylMm!ylAgQ27!yl2L!yl'f!#9D29!#9D~!#9D~!#9Dc!ykCJ!yk,!yf-!~|$fFfB!yk%!#G$$!yk&L!#4S3!yf5o!yh6J!yhNf!yh,IO2S2:!#4S&h!ye1h!yeMl!yeAfQ!t3%!ye-K!ye'e!#4S~!#4SH!yE~!yEP!#42>GfCf?!#42,!#4$|28!x|%!#3T$!~<~!~<<!wV~!wV0!wq^O!wq,Op+01Np+01Mp+01L!#8}+!~H%!~8&Q!~84}f|f{fz!x$0!wx5O!~8Nk!~8,NO2S2;O4!#8w$m!~81m!~8Mq!~8AkQ!t3%!~8-P!~8'j!~8~!~8J!s-$!#8t~!#8t=!yYCM!yY,!yO%p!~V+fIfEfAp!#FP'!yY&O!yY4!yU3sfr!yY6M!yYNi!yY,LO2S2<!#8k&k!yY1k!yYMo!yYAiQ!t3%!yY-N!yY'h!yY~!yYB!y4~!y4GN!y4,N!y92fJfFfBp!#Lc'!y4&PO2f>!y40!#3e4s!y46N!y4Nj!y4,MO2S2=!y4'l!y41l!y4Mp!y4AjQ!t3%!y4-O!y4'i!y4~!y4@!y2~1!yVjS!yV,Sp+01Rp+01Qp+01P!#:?+!yf%!yV&UO2S2!$$C1p!#}-3!#:S-!yb5S!ybNo!yb,RO2S2?O4S2@!#:N$q!ye1q!yeMu!yeAoQ2?!ye2T!ye'n!ya1S2AO!#:Q~!#:Q~!#:QP!ybCP!yb,Pp!#A$0fLfHfDp!#E~'!yb&RO2f@!#4:/~!#@}5!yV5P!yVNl!yV,OO2S2B!#4:&n!yS1n!ySMr!ySAlQ!t3%!yS-Q!yS'k!#4:~!#4:8!x{~!x{>Q!x{,Q!y$2fMfIfEp!#L$'!x{&SO2fAf=!#3\0@!y$6!x~5Q!x~Nm!x~,PO2S2C!x~'o!x~1o!x~Ms!x~AmQ!t3%!x~-R!x~'l!x~~!x~8!x|y!yQpW!yQ,Wp+01Vp+01Up+01T!#:2+!yf%!yQ&YO2S2D!#:24!#kT,p!$/66!yr%!yf5W!yfNs!yf,VO2S2EO4S2F!#:>$u!yi1u!yiMy!yiAsQ2E!yi2X!yi'r!ye1S2GO!#:>~!#:>~!#:>G!#@q^OfKfGp!#@q+2>fCf?!#@g~Q2@!#3u$!#@;$!#>{~!#8Iq!w-CT!w-,T!w32fPfLfHp!#Kf'!}m&VO2fDf@f<!w5/C!w:?!w85T!}aNp!}a,SO2S2H!#8I&r!}^1r!}^Mv!}^ApQ!t3%!}^-U!}^'o!#8I~!#8I-!xtp!yRy[!yR,[p+01Zp+01Yp+01X!#8A+!yl%!yR&]!#X32p!#j\5p!#8R?!yd6[!ydNw!yd,ZO2S2I!#_+&y!yd1y!ydM}!ydAwQ!t3%!yd-\!yd'v!yd~!yd0!s-&!#8A~!#8A:!y\CV!y\,!#>r,!yL$fRfNf!y5$!#EZ$!y\&XO2!#pp$!y\/!#>oC{!yP6V!yPNr!yP,UO2S2J!#46&t!yP1t!yPMx!yPArQ!t3%!yP-W!yP'q!yP~!yP&!xk~!xk+!#Dd>SfOfKp!#Dd+2D!#p7$f;!#DZ~!#DZ'2F!xM%!#D-$!#Bnv!w#g!wf~Q1nf_!wf,_p+01^p+01]p+01\!#81+X!vp$!}S&aO2S2K!#844!#co2p!#8H?!wy6_!}bN{!}b,^O2S2LO4S2M!#87$}!}e1}!}eLp+01B!}hA{Q2L!}h2`!}h'z!}d1S2N!#8=~!#8=~!#8=6!y_CY!y_,Y!yJ,p+01VfUfQf!y0$!#EN$!y_&[O2!#p9$f=!y\,!#>`Fp!~X&!yY5Y!yYNu!yY,XO2S2O!#8=&w!yV1w!#8=L{!ySAuQ!t3%!yS-Z!yS't!#8=|!xc~Z!xc,!#DJ,p+01WfVfRf!~r$!#K8$Q1O!#oa$f>f:!x\'!#DCKp!xa$!x_5Z!x_Nv!x_,YO2S2P!x_'x!x_1x!x_M|!x_AvQ!t3%!x_-[!x_'u!x_{!x]^!s/k!yMCc!yM,cp+01bp+01ap+01`!#9k+\p+01[!#32%eO2S2Q!#9k4!#V4,p!$'T5p!#:#0!yW6c!yWMp!$D}$!yZ'bO2S2RO4S2SQ1}O3p+01B!y`0!s81!#9tFF!yf@!tO%2R!yi2d!yi'~!ye1S2TO!#9w~!#9w~!#9w+!ybC\!yb,!yH%p!#4;'fXfTf!y-$!#EG$!yb&^O2!#o_$f@f<!y_'!#@=Ap!$]H1!y_5\!#48Mx!y\,[O2S2U!#48&z!#480z!#48L~!#48@xQ!t3%!yM-]!yM'w!#48t!xUu]!xU,!#Et$p!xZ+fYfUf!~b$!#J{$!xU&_O2!#o9$!#?G%!xU$!#EqFp!xZ+!xU6]!xUNy!xU,\O2S2V!xU'{!xU1{!#3&O@!xXAyQ!t6%!xX-^!xX'x!xXs!xVU!s/t!yOCg!yO,gp+01fp+01ep+01d!#9b+`p+01_!yO&i!#]Z6!#W`2p!#9s?!yO6g!#9_PD!yR,fO2S2W!#]]%p+01F!#9\3F!yXPJ!#9\CDQ!t?%!y[-h!y[&p!$q2$!#38r!s-$!#9\~!#9\7!#R|^[fWf!xu$!#R|%2K!#nv$!#Wh%!#Rr~!#Rr/2M!#3[$!#RF$!#Q'`!vWl`!vW,!|j%p!v\+f\fXf!|S$!#JL$!}+&bO2!#nN$!#=-&p!#CVDp!vc1!v^6`!#7UM|!}%,_O2S2X!#7U&~!#7U0~!|{PC!#7U@|Q!t6%!|x-a!#7U&{!|uk!xEL!s/}!yGCk!yG,!s'$jp+01ip+01h!#7M+dp+01c!yG&mO2S2Y!#7P4!#Q?2p!#7d?!yJ6k!#7PPH!yM,jO2S2ZO4S2[!#7S'J!#7S3J!yVPN!#7SCHQ2Z!yY2l!#7S,G!yX1S2\!#7V~!#7Vw!ySCb!yS,!#PY,p+01_f^fZf!xm$!#D[$!yS&dO2!#n:$!#W8&p!#PVNp+01H!yP6b!#3tM~!yM,aO2S2]!#3t%p+01A!yJ4A!yJPE!#3z@~Q!t<%!yG-c!#3z&}!#3zd!x<c!#Ut>_f[f!~0$!#Ut%2Q!#m\$!#<e&p!#UjT7!#UjV2S!ws+!#U8$!#SrV!vGC!s/~!s/'!wRCo!wR,op+01np+01mp+01l!#7=+hp+01g!|h&qO2S2^!#7=4!#Aq,p!$#65p!#7Q0!|k6o!#7=PL!|n,nO2S2_O4S2`!#7='N!|q4!s8$S2a!|tLRf1O2S2b!#7C?LQ2_!|z2p!#7C,K!#7;&c!}$_!s-$!#7C~!#7C5!yPCe!yP,!#N+$p!~-+faf]f!xe$!y'%!yP&gO2!#m@$!#Tc&p!#N+Ip!$Xk+9!yM4e!yMQB!yM,dO2S2d!#7=,D!yJ4D!#7=OH!#=aCBQ!t?%!yD-f!yD-A!#7C\!x4Zf!x4,!#S?,p+01cfbf^f!}x$!#IS$!x4&hO2!#li$!#<J&p!#S?Np+01Lf:f6!x42f!x4QC!x4,eO2S2e!x4-E!x44E!x4PI!x4DCQ!t?%!x4-g!x4-B!x4[!#7sB!s/~!s/'!yFCs!yF+23p+022p+021p+020!#8~+lp+01k!yF&u!#Yd6!#CL2p!#97?!#8{423!yFQP!yF+22O2S2f!#Yd,R!yF4R!yFPV!yFDPQ!t?%!yF-t!yF-O!~T]!s-$!#8o~!#8o4!y8Ch!#3X+!#>v$p!#3b'fdf`f!xK$!xi%!y8&jO2!#l8$!#Ut&p!#O=Dp!$WB1<f8!#3X1h!y8QE!#3X+gO2S2g!#3X,G!y84G!y8PK!y8DEQ!t?%!y8-i!y8-D!y8U!w{Qi!w{,!#TB$p!x$+fefaf!}M$!}k%!w{&kO2!#k^$!#=e&p!#T?Ip!x$+f=f9f5!w{0i!w{QF!w{,hO2S2h!w{-H!w{4H!w{PL!w{DFQ!t?%!w{-j!w{-E!w{S!#7TT!#8M~!#8M7w!#8M+7p+026p+025p+024!#8M'2!ut$o!y>&yO2S2i!#8P4!#?T2p!#8d?!#8P57!yAQT!#8P+6O2S2j!#8P,V!yA4V!yAPZ!yADTQ!t?%!yA-x!yA-S!~>U!s-$!#8P~!#8P3!#`p^gfcf!x=$!#`p%2Y!#j}$!#U1&p!#`fT?f;f7!#`fR2[!~~+!#`4$!#^k@!unHl!un,!#A/$p!us+fhfdf!yg$!{P%!{z&nO2!#jC$!#;9&p!#S7Dp!uz1!$$i%4!uu-l!{wQI!#6:+kO2S2k!#6:,K!{w4K!{wPO!{wDIQ!t?%!{w-m!{w-H!{wK!#5Kf!#62~1nf{!#62+;p+02:p+029p+028!#62+4p+023!y6&}!#GY6!|]-p!#{25p!#6C0!#6/5;!y6QX!#6/+:O2S2lO4S2m!#62'Z!y94Z!y9P^!y9DXQ2l!y92|!y9-WO!#62~!#62c!y%@n!#39+!#_W,p+01kfjfff!x2$!xP%!y%&pO2!#i`$!#T$&p!#_TNp+01T!$B8%6!#39,n!y%QK!#39+mO2S2n!#39,M!x~4M!x~PQ!x~DKQ!t?%!x~-o!x~-J!x~E!wY?!#d7>kfgf!|j$!#d7%2^!#hv$!#:^&p!#d,T!$#&%OOf3!#d,L2`!w5+!#ce'!#cVEzf5f1O2Q!#cP3!#bs>!#6&x!#6Wnp!$BM$!#6Z&?p+02>p+02=p+02<!#6Z+8p+027!|W%p!#Z>$S2o!#6`4!}A3p!#6t?!#6`5?!|]Q\!#6`+>O2S2pO4S2q!#6`'^f0O3S2r!|c0!s;&s!|fLb!#i;$t!|i@\Q2p!|i1p!#bl$!|l+[!y:%S2uO!#6o~!#6o]!~37q!y5,!#]:$p!~=+fmfife!xQ,!#6f%sO2!#i4$!#R9&p!#]:Ip!$R7+!$?7%OOf5!y/&1!y/QN!y/,0O2S2v!#6f,P!#6f3P!#6fGzf7!~c$!y+%T!#6lCNQ!tE%!#6l,r!x~-MO!#6l;!wN6r!wN,2!wS2fnfjf!|`$!|~%!wN&tO2!#hN$!#;8&p!#agNp+01X!#~8&OOf6!wN&2O1f2!wNMO!wN,!|S$w!wN-Q!wN4Q!wN42!wN88!wN-U!wNDOQ!tE%!wN-s!wN-N!wN;!#7K~!#7K-!#7f`!&2^+2Cp+02Bp+02Ap+02@!#7f+<p+02;!#7f+FO2S2x!#7f3!yq4p!#7z?!#7f5C!}]Q!&33+2BO2S2y!#VQ,b!y54b!#AEOf!y/D`Q!t?%!#7Z0E!y2-!&3E3S2z!}],!s-$!#7Z~!#7ZE!#3%,t!xx,!#Lz$!x@,fpflfh!x7,!#3%%vO2!#gw$!#SP&p!#\6Dp!$P$1!$?3%OOf8!xr&4O1f4!xrMQ!xr,3O2S2{!#3%,S!xr4S!xr44!#3%7:!#3%,W!xxDQQ!tE%!#3%,u!xu-P!#3%4!w=,u!w=,5!wB2fqfmfip!|S+!w=&wO2!#g9$!#;j&p!#`RIp!wB+!#~>&OOf9!w=&5O1f5Q1lf1!w=HR!w=,4O2S2|!w=-Tf1!w=2!s8,cQ1`!vz%!wD$5!wD8;!wD-X!wD?!tY&2!&DG01fv!wD%!y7%!wB5!#7?~!#7?j!&%w+2Gp+02Fp+02Ep+02!&5R+2@p+02?!#7?+JO2S2}!#7?46!yu7p!#7S:!#7?5G!#7?P!&&F+2FO2S2~!#7?,f!}K4f!#7?Ojf1O2S30!}H@dQ2~!#7B4I!}K-!&&[3S31!#5r%!#7B~!#7BM!#l^Csfofk!x/,Q2i!#fe$!#Rx&p!#lTT!$==%OOf;!#lT,7Q1lf3!xh/g00XJQ1!#Y=+!#OJ%!tq,ftfpfl!yz,!#4k%zO2!#ej$!#9+&p!#_1D!tx2!#zC&OOf<!ts&8O1f8Q1lf4!ts,!tl$!z^:V!z^,8O2S32!#4l,Xf5O3S3!za1!s;$!#4o+5!#4o'9!#4o7?!#4o,\!#4o>5!t\%3!&=r05fz!zh%!sE$U!zf34!#4r~!#4rj!&a1,2Kp+02Jp+02Ip+02!&1$+2Dp+02C!#4o+NO2S35!#4o4!#f1,p!{q6p!#@>1!#4o4!%|G6S36!#4r=h!y:,JO2S37!#4r,j!#4r3j!#4rOn!#4r$8!#4r?hQ37!#4r4M!#4r,g!#4r4!#42&!#4r~!#4rI!uQ%i2C3ms!&b7$C!w3<U!w3,7O2S3:!}G-Wf4!w32!s8,!}D$4!}D+8!}D8>!}D-[!}D?4!tY%3!&/304fy!w:%!sE$T!w:3Q1RQ33Q3!#op~!#opi!}H=p!$`6&Dp+01@p!}Q,35f{fw!#9b$!#e\%!}DS!#:/%OOfO!}D-KQ1lfG!}D/;Q!}G$!{&~!{&Tf0!#f{,m!zQ+Zf7!zQ2[f8!zQ/8!zQ+<!zQ8B!zQ-_!zQ?8p+01Y!|+,;O!#8y08f}!z[%!sO$X!zY1g00XhS3<!ynd!zU~!zU0Np+02Mp+02Lp!zd&!$U`$Gp!$}p%!#G3%!#9$+QO2S3=f~fzfvfr!#]c'!#hR%p!#xB5p!#B&6!#^%%OOfR!zb&NO1fNQ1lfJ!#?:-!tx;!#:q+!to&3=!#:d4!tbR!#:d4N!#HUP!&36+2MO2S3>!#:a,m!#:a3m!#:aN21!#RtCkQ!t?%!#:^0P!#:^,!&3H~!&3H_fyQ!|D~!|DA!|;L!|612Jp!$^p&Fp!%<D%!#PC%!|;,PO2S3?f}fyfu!#V\$fep!zROp+023!#Vz&OOfQ!zW&MO1fMQ1lfI!|;7!tx8!|>'!tr&3?!|>5!teR!|>5M!|>Q!&/e+2LO2S3@!|>-l!|>4l!|>P0!|>DjQ!t?%!|>1O!|>-i!|>~!|>Xfu!|6~!|69!|,L!z-12Ip!$m-&Ep!%EF%!#YE%!|,,OO2S3Af|fx!#Qt$fhfdp!zAOp+022!#R:&OOfP!zF&LO1fLQ1lfH!|,7!tx=!|0%!tu&3A!|05!thR!|05L!|0Q!&>}+2KO2S3B!|0-k!|04k!#M'Oo!#M'$C!|3@iQ3B!|35N!|3-h!|3~!|3Pfq!|'~!|'0!{zC3;!#IpY!#T6~!#T6+!#Ij~!#Ij;fm!wd~1!#4WN!wS12Gp!#Fn'f~p!#w>'!#4T+MO2S3D!#Fn-fb!w]Pp+020!#}q&OOfN!wb&JO1fJQ1lfF!#4T6!tuJ!th$!yL2!thR!yL5J!#4TP!&e&+2IO2S3E!#4T,i!#4T3i!#4TOm!#=^CgQ3E!#4Q4L!#4Q,f!#4Q~!#4Q>fi!{[y!{RL!yV12Fp!#F,'f}p!$#e'!{R,LO2S3F!#F,-fap!ycOp+01o!#v%&!'J`$!yh$IO1fIQ1lfE!{R7!tuJ!th&!{R0!thR!{R5I!{RQ!&fl+2HO2S3G!{R-h!{R4h!{RPl!{RDfQ!t?%!{R1K!{R-!&f~~!&f~7fe!{Jp!{AL!yE12Ep!#EA'f|p!$/{'!{A,KO2S3H!#EA-f`!yRPp+01n!#pU&OOfL!yW&HO1fHQ1lfD!{A7!tuJ!th+!{A-!thR!{A5H!{AQe!{A,GO2S3I!{A-g!{A4g!{APk!#EC$J!{D@eQ3I!{D5J!{D-d!{D~!{D0fa!{<g!{3L!$#Y2p!#DO'f{p!$#_+2}!#gA-f_!y7Pp+01m!#zJ&OOfK!y<&GO1fGQ1lfC!z~7!thU!$%<~!#F;$!#~wsf]!x\^!xSL!vd12Cp!#CS$fzp!$NL'!#4]+IO2S3K!#EJ-f^!vnPp+01l!$D=&OOfJ!vs&FO1fFQ1lfB!x]7!trG!te0!xZ&!teR!xZ5F!#4ZP!'=k+2EO2S3L!#4Z,e!#4Z3e!#4ZOi!#<uCcQ3L!#4W4H!#4W,b!#4WzfY!ziU!z`L!xg12Bp!#Ba$fyp!$V%'!z`,HO2S3M!#DX-f]!xtPp+01k!$;[&OOfI!xy&EO1fEQ1lfA!z`7!trG!te27!teV!z`5E!z`Qb!z`,DO2S3N!z`-d!z`4d!z`Ph!z`DbQ!t?%!z`1G!z`-a!z`sfU!zXL!zOL!xV12Ap!#Ao$fxp!#r='!zO,GO2S3O!#Cf-f\!xcPp+01j!$GC&OOfH!xh&DO1fDQ1lf@!zO7!trG!tef!zO5D!zOQ!'Sf+2CO2S3P!zO-c!zO4c!zOPg!zODaQ3P!zO5F!zO-!'SxkfQ!zGC!z>L!$Sj2p!#A/$fwp!$Sm+2x!#Bq-f[!xEPp+01i!$j7&OOfG!xJ&CO1fCQ1lf?!z17!te~!te1!$UGI!$S,TfM!wj:!waL!uu12?!$#y$p!#kk'!~v,EO2S3Q!#B#-fZ!v#Pp+01h!$_>&OOfF!v+&BO1fBQ1lf>!wk7!toD!tbj!wh1B!~sQ!'mL+2AO2S3R!~s-a!~s4a!~sPe!~sD_Q3R!~s5D!~s-!'m@[fI!yw1!ynL!wx-p+02>!#}T$p!#kS'!yn,DO2S3S!#A5-fY!x,Pp+01g!$jV&OOfE!x2&AO1fAQ1lf=!yn7!toD!tbl!yn/A!ynQ!'}C+2@O2S3T!yn-`!yn4`!ynPd!ynD^Q!t?%!yn1C!yn-]!ynSfE!yf$!y]L!wg-p+02=!#{+$p!#kd'!y],CO2!#>Y-fXp!wqOp+01f!%5/&OOS3UfD!wy&@O1f@Q1lf<!y]13U!xD+@!xDQ]!xD,?O2S3V!xD-_!xD4_!xDPc!xDD]Q3V!xD5B!xD-\!xDKfA!x<$!x3C!x--p+02<!$B9$p!#hE'Q2o!#<Q-!%jg$!w|Lp+01e!%%I&OOS3WfC!w^&?O1f?Q1lf;!x%2!sI1!x%9!${H$!${9EzfEf1O2Q!${33!$zS>f=!vY$!vP:!vK-p+02;!#v5$p!#cT'!{],AO2!#;C-!%sY$!vULp!~f$!%1Q%OOS3XfB!v7&>O1f>Q1lf:!vZ2!sI6!{]I[!{],=O2S3YO4S3Z!{`+]!{`4]!{`4>!wE8D!$E,,a!{fD[Q3Y!{f5@!{f-Z!{f;f9g00YBS3[!ww3!$@r2!#rZ$p!#`M'!ww,@O2!#9L-fUp!wrOp!~A$!%Qs%OOfA!wQ&=O1f=Q1lf9!wQ,S3\Q3\!wW>Z!wW,<O2S3]O4S3^!wW$S3_p+01\f9O3S3`!w]0!s;$!s8$cQ1`f9O!$Ik&=!wd8C!wd-`!wd?9!tb%3!%xR09f~!wa%!sE$Y!w]1S3!+H,$Y]Q1nQ3\O2Q3[Q3`Q3ag00Z7!uk&3^Q1uO3S3bQ!uN+!+Ix$[BS3c!sL'Z!vB3!+GM$fO4S3d!sB41BQ1gO4S3e!sf'eg00\HQ12O1O3S3fO3O3O3f0!tq$\hS3gQ1SQ1Up!#Ws&hQ1S!s3$!+MC+!v,$Q!s+$Sp!$_-&Q1Wf1Q2p!uk$1!sI0,2Fp!sI,!#}:%!sI2!&a3$!sH&!$Y4$1g00]^S3!$<J%Q!tY+E!tY-!t~/EO2S3jQ1W!sK&Y!ty5^f3!t4%3Q3T!ty;!sI+!ty<!sH,!ty&Q!tt,!tO'F!tO%!to&Zp!$k8%3k!sF,]!to5!$cH%Wf5Q2y!to;!sI+!to<!sH,!to5!tO'G!tO%!to/GO2S3l!sF,^!to5bf7!t&%7Q3N!to;!sI+!to<!sH,!to5!tO'H!tO%3g!~6,ffCO3S3m!sp$!~9$C!tq&dfG!~98M!yn$!$nS<Cp!$nS6!s<$!$nS%!s2$!$nS/!v23d!#3g$Wf9Q2~!v2;!sI+!v2<!sH,!v25!uh-D!uh+H!uh8N!uh%!#w#;Dp!#w#6!s<$!#w#%!s2$!#w#/!wK$!uh-ff;!t{%;Q3!&5;$1S3n!uk5!sL+!uk'S3o!un4!sK,!un&S3pQ1RQ3p!uw$S3q!w;'!t1%3oQ!s9&!tA7<!st%<!w-=!sH,!t>+r!s~$r!w7-g!w4&!{y$!#B?$dfK!w78Q!w7%!$gZ;Gp!$gZ6!s<$!$gZ%!s2$!$gZ,!u%0+01hf=!u&%=Q37!uL72Fp!sI,!uo<!sH,!yw5!uY'L!uY8R!uY%!$D0;Hp!$D06!s<$!$D0%!s2$!$D0,!yh0!u6$?!tl%?!yB-t!u94!sK,!x&+u!x&$u!yB&v!v\5j!s\,3@!v9,3tQ3v!tY%!t65!+^<$f@!t6-w!s[$w!vR&!u6$dfO!vM8U!#?6+22!#?6>Kp+01!'Mf+2NO2S3x!vc0!sI$!'L\%!s2$!'L_'!u^3lfA!u+%AQ3xO!y<:!sI+!y<<!sH,!y<4!ug<V!ug-3!ug?Lp+01!'JO+2O!$dd1!sF$!'IB%!s2$!'IE'!yG11B!#8H$WfC!wi-y!wi$y!xy&z!v?3n!sZ-!tO'!%1y&!vI6!sS,!vI'3z!tX%y!vS4D!sR%D!vS1!u&$!vH1Y!vH-6!vH5S3{!vK,Op+020!tz,RO2S3!%/x0Op!$y~$Q1b!s2%o!y282!+Fy%WfEQ3|!ug;!sI+!y2<!sH,!#3H4!u/-Pp+021!u/,S!xT2Pp+01V!u+%!sR$0!xR:G!t>%G!xR-}Q3i!uT32!sO-!tB'T!xG=!sS,!u^-!t#$!tU'!t3$3g!uE&!t2$4!t%,VO2S3~O4S40!uK-!yy$Y!uK%!sX$3!wO74!+2D$WfIQ3!#>j;!sI+!wO<!sH,!wO4!tc0Tp!#P;$Q1b!s2$24!w-&!sG'Up!%Q9$S41Q1b!s5$25!u,56!'~v$Wf!%]?+2X!w$=!sS,!u7;!sH,!u75!tX$V!tE$O2g00^:S4!+kU$fp!%+G%43!+ke'p+02ZO2S44!tJ$O2S45!u538fM!t>%MQ44!u';!sI+!u'<!sH,!u'53Q!tr&gp+029O2S46!tr0!w'$7p,1BO2S48!tq39!'q3$WfNQ4!#=z;!sI+!tq<!sH,!tq56!tq0:O2S49!tq0\O2S4:!tq';!tq3:!'lp$WfOQ4:!tq;!sI+!tq<!sH,!tq59!t9&;fPO2S4<Q1Wf!%D7,^O2O2S4=fFQ3[!sQ&=!'[B$Wf!%@H,_O2O!+jr$4O1i2D3H2!+bb$Di2E3H2!+ba$EQ4<Q4=g00_WS4>!#7-'000!uE+QO2S4?!t,&fO2S4@fC!tK&!sG$S!tK%S!sD$!tA'!t:'F3H1!+c/$FQ4?Q4@Q!t561BfRO2S4A!sn&gO2S4Bf@!t4'1BfTO2S4CQ1WfT!sF&D!t93G2H9!s2$GQ4AQ4B!t8:SO2S4EQ4Df=!t--UO2S4FQ1WfU!t-&G!t-3H3H1!vU%HQ!sg$!t/33[!yC0?!'lN$!u$$!w]'!$,`%S4HO1S4I!yS5!sY,!yS$S4JO1S4K!sO,4CQ4DO2S4LO1S4M!#>$$4NO2Q4H!#R%$p+02@!uG%O!uG&!tM'b!yz%>Q!s@%!%8z,c!yF$6!#dj$WfW!s@,d!sZ&!u[%f0!sI$4>g00`4S4PQ4>f0O2S4QpB212Ei2I3H15!s3$Ii2J3H2!+j%$J!vf%f0O!s6%IQ4IeQ3[Q4KQ4NQ4J!u4&!u}$!u4$R!u4&f!u&&R!u&&fO2f5!tx-f!tn7Q!t_&F!tX%!tQ;K!tQ%MQ3iQ4LQ3gQ4FQ4G!sg$F!t>&gO2f4!t>-g!t>/4!%Z$$WfX!s?21!s?$4>f1f3!t`&!vK$1O2!ta'212H!s+$G!tsAMeg00`SO4O4O4!s]4!uX%ES4Si2K3H2!#d6$KQ4;Q4S!s2%p+01aO6S4Ti2L3H2!{:%LQ48Q4T!s2%!sI+Ui2M3H1!|Y%MQ45Q4U!s2%!sI&i2N3H2!~3%Ni2O3H1!+oo$O!u&+Mi2P3H1!+ox$Pf2O5i2Q3H18!s7$Q!uN%f2!sT&Oi2R3H1!#4N$R!s=+P!s+$H!s6+Ii2S3H1!u2%S!s=+R!s+$G!s6+Hi2T3H1!u|%T!s=+!v$%Ff:!s6&Gi2U2H!t_%Uf:O5i2V2H!u?%Vi2W2H!u4%W!#E6$5i2X2H!sa%Xi2Y2H!t}%Yp+01TO5i2Z2H!~|%Zi2[2H!tN%[p+01SO5i2\2H!u0%\i2]2H!v]%]!#Ic$5Q!#cf'2q!#c/&dQ!#b{$f1O2ei2^2Ha!sZ$^i2_1!s1%_g00`oQ3bQ3_O2ef1O6f0!y<%!s$Ci2`4RES!xk%`i2a2M!xT%af1f0O2n201100001012!s/$0!u%&fxf0O!v:%]!sR'1!sR:!s+$!#8b$2i2b1x!s}112b!sQ13!tK7!sL44!sLCi2c3t6!%=/$c!sSEd3t5!sS%d!sSEe3t4!sS%e!sSEf3t3!sS%f!sSEg2b!z=%g!sREh2b!wI%h!sREi2b!zv%i!sREj2b!{>%j!sREk2b!{W%k!sREl2b!{w%l!sREm2b!|8%m!sREn3t2!w#%n!sSEo3t1!sS%o!sSEp3t0!sS%p!sS=Q!,3\H!+Z@&ifh!,0l7QfMfLfOf3f2f1ONS4Vei2q1!#5W$q!s+$Ci2r3st!t`%ri2s1r!s1$s!#oi$StQ1nQ1oQ4V!#SS,Ci2t2s'!s2$t!s+$_eO:i2u2DD!sd$ui2v2DB!s2$vi2w2DF!s2$wi2x3FRM!s3$xi2y2M!#:;$yi2z3SS!th%zi2{2T!#7t${i2|4SPH!sM%|i2}3GLO!s3$}i2~2!s2&~i302!#3|$30i313H!,$q$31i322Ht!s2$2i333Hfl!s3$3i342Hp!s2$4i352Hw!s2$5i363H!,&a$36i373H!,&`$37i383H!,&_$38i393H!,&^$39i3:3H!,&]$3:i3;3Ha!x_$3;i3<2Hy!s2$<i3=2HS!s2$=i3>6canar!sB%>i3?2lo!s2$?i3@2s!u%%@i3A1m!s1$Ai3B2fc!s2$Bi3C1!vq$3CpB01!#AA%!}q%!~K%8i3D3s!#:t$3Di3E3s!#GW$3Ei3F2s9!s2$Fi3G2s8!s2$Gi3H2s!uo%Hi3I2s!un%Ii3J2s!um%Ji3K2s!ul%Ki3L2s!uk%Li3M2s!w9%!xL%!#=~$:!s+$;!s+$<!s+$=!s+$>!s+$?i3N2!vH&Ni3O2s!t}%Oi3P2s!s>%!y%%@!s+$A!s+$Bi3Q2t!x$%Qi3R2g!s2%Ri3S2s!s2%Si3T2ra!s2$T!,Mys!#xW'f5f4O4!,N-0ei3U1H!tH$Ui3V1!x7%Vi3W2!z9&Wi3X1!tv%Xi3Y1!z7%Yi3Z1!x|%Z!~x+0113X!~x'0120i3[2p!v8%[!sL83X12!sF90!sFMi3\1!z$%\o").
Qed.
  Lemma fpcalls_3of2 : forall cs, Forall (fpcall_stmt Fp B BS SINK TOPOK OUTFP) cs -> Forall (fpcall_stmt3 Fp B BS B BS SINK TOPOK OUTFP) cs.
  Proof. intros cs H. eapply Forall_impl; [|exact H]. intros c. apply fpcall_3of2. Qed.

  Lemma arg_ok_3of2 : forall m lo sp ap w a, arg_ok Fp B BS m lo sp ap w a -> arg_ok3 Fp B BS B BS m lo sp ap w a.
  Proof.
    intros m lo sp ap w a H. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
    destruct H as (slack & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). exists slack. repeat (split; [assumption|]). exact H7.
  Qed.
  Lemma args_ok_3of2 : forall m lo sp ap ws args, args_ok Fp B BS m lo sp ap ws args -> args_ok3 Fp B BS B BS m lo sp ap ws args.
  Proof.
    intros m lo sp ap ws args. revert ws. induction args as [|a args IH]; intros ws H; [destruct ws; exact I|].
    cbn in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2]. split; [apply arg_ok_3of2; exact H1 | apply IH; exact H2].
  Qed.
End Bridge.

(** the validating pass [printf_core(0, fmt, &ap2, nl_arg, nl_type)]: on a format accepted by
    [pass1_ok] it returns 0 having written only its own frame (sink-independent; a2 = &ap2 is only
    stored; the stack depth asked is printf_core's full PC_DEPTH for uniformity with the second pass) *)
Definition printf_core1_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary.

Definition printf_core1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (canary : word) (fmt : list Z),
    bytes_at psegs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
    pass1_ok fmt = true ->
    a0 = Z_to_bv 64 0 ->
    stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) ->
    ssp_cells m canary -> mem_inv psegs m ->
    (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) ->
    (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= 2^64) ->
    evt psegs (printf_core1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrU.f_printf_core) fc None m (seg_rom psegs)).

(* ================================================================= *)
(** ** §3 The two sinks of this program (cjson's third, vsnprintf's, dropped) *)
(* ================================================================= *)


(** no constraint on the caller's sp (the static FILEs lie below the whole stack) *)
Definition TOPOK_none (sp : Z) : Prop := True.

(** *** stderr ([__stderr_FILE]        , fd 2, unbuffered) while vfprintf lends it the
    80-byte [internal_buf] at B: [buf] = the bytes buffered so far (wbase = B,
    wpos = B + |buf|, wend = B + 80); F_ERR clear; write = __stdio_write. *)
Section StderrSink.
  Context {St : Type}.
  Variable B : Z.

  Definition SINK_stderr (m : mem) (bs : list Z * St) : Prop :=
    let buf := fst bs in
    exists (flags mode : word) (tail : list byte) (rest : list byte),
      rw_cells psegs m RSTDERR (file_cells flags (B + 80) (B + zlength buf) B F_STDIO_WRITE B 80 2 mode 0xffffffff tail)
      /\ Z.land (bv_unsigned flags) 32 = 0 /\ Z.land (bv_unsigned flags) 8 = 0      (* !F_ERR, !F_NOWR *)
      /\ rw_cells psegs m B [CB 80 (zb buf ++ rest)]
      /\ zlength buf + zlength rest = 80
      /\ B + 80 <= 2^47 /\ GLOBALS_TOP <= B. (* spec 2026-09: 2^47 = TASK_SIZE *)  (* B is in vfprintf's frame: word arithmetic on wpos/wend is exact, no overlap with the FILE *)

  (** [__fwritex(s, l, stderr)] in that state (musl: l > wend - wpos -> __stdio_write(f, s, l)
      = writev(2, [buffered; s]) (or [s] alone when nothing is buffered), which empties the
      buffer; else memcpy into the buffer — lbf = -1: no line buffering) *)
  Definition OUT_stderr (s : list Z) : M (list Z * St) unit :=
    fun bs => let '(buf, st) := bs in
      if INTERNAL_BUFSIZ - zlength buf <? zlength s
      then ebind (stdio_write 2 buf s st) (fun r => ITree.Ret (Ok (tt, ([], snd r))))
      else ITree.Ret (Ok (tt, (buf ++ s, st))).
  Definition OUTFP_stderr (y w p fl t : Z) : M (list Z * St) Z := fun _ => ITree.Ret Unr.
End StderrSink.

(** *** stdout ([__stdout_FILE]         with its own 1024-byte buffer), write mode active *)
Section StdoutSink.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition SINK_stdout (m : mem) (st : St) : Prop :=
    let so := get_so st in
    so_active so = true /\
    exists (flags mode : word) (tail bufbytes : list byte),
      rw_cells psegs m RSTDOUT
        (file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so)) RSTDOUT_BUF
           (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE)
           RSTDOUT_BUF 1024 1 mode
           (if so_lbf_nl so then 10 else 0xffffffff) tail)
      /\ Z.land (bv_unsigned flags) 104 = 0                       (* !F_ERR, !F_NOWR, !F_SVB *)
      /\ rw_cells psegs m RSTDOUT_BUF [CB 1024 bufbytes]
      /\ firstn (length (so_buf so)) bufbytes = to_bytes (so_buf so)
      /\ zlength (so_buf so) <= 1024.
  Definition OUTFP_stdout (y w p fl t : Z) : M St Z := fun _ => ITree.Ret Unr.
End StdoutSink.

(** [__stderr_FILE] between stdio calls, as the printf family needs it: Ref/Exit.v's
    [stderr_file] (unbuffered: buf_size 0, wpos = wbase, lbf -1, write = __stdio_write) with the
    two flag bits its code branches on pinned: F_NOWR (8; [__towrite] would fail) and F_ERR (32)
    clear.  (vfprintf itself clears F_ERR around printf_core and ORs the old bit back at the
    end, so only F_NOWR is essential; both hold throughout: the image initialises
    flags = F_PERM|F_NORD = 5 and nothing on the modelled paths sets either bit, since writev
    never fails or falls short under Lib/Decode.)  [stderr_wfile_file] gives Exit's predicate. *)
Definition stderr_wfile (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells psegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE AddrU.d_stdout__buf 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0.
Lemma stderr_wfile_file : forall m, stderr_wfile m -> stderr_file m.
Proof. intros m (flags & mode & e & wend & tail & H & _). exists flags, mode, e, wend, tail. exact H. Qed.

(** *** The hypotheses about REF-STDIO's functions (proved by the REF-STDIO task) *)

(** [__fwritex] on stderr-with-lent-buffer implements [OUT_stderr] *)
Definition fwritex_stderr_stmt : Prop :=
  forall (St : Type) (B : Z),
    @out_stmt (list Z * St) RSTDERR B 80 (SINK_stderr B) TOPOK_none OUT_stderr.

(** [__fwritex] on stdout implements Spec/Stdio's [stdout_fwritex] *)
Definition fwritex_stdout_stmt : Prop :=
  forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
    (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
    @out_stmt St RSTDOUT RSTDOUT_BUF 1024 (SINK_stdout get_so) TOPOK_none (stdout_fwritex get_so set_so).

(** stderr's final flush in vfprintf: the INDIRECT call [f->write(f, 0, 0)] = [__stdio_write]
    at         with a0 = stderr, a1 = 0 (unused: l = 0), a2 = 0: [writev(2, ..)] of the
    buffered bytes (Spec/Stdio.stdio_write 2 buf [], with the retry loop), after which wpos = wbase = B. *)
Definition stdio_write_flush_post {St : Type} (B : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232); (B, B + 80)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ SINK_stderr B m' ([], st')
    /\ ssp_cells m' canary.
Definition stdio_write_flush_stmt : Prop :=
  forall (St : Type) (B : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (buf : list Z) (st : St) (lo : Z) (canary : word),
    SINK_stderr B m (buf, st) ->
    a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->   (* a1 = 0: its iovec entry {0, 0} passes access_ok *)
    stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) -> (B + 80 <= lo \/ bv_unsigned sp <= B) ->
    ssp_cells m canary -> mem_inv psegs m ->
    implM psegs (stdio_write 2 buf [] : M St unit) st
          (stdio_write_flush_post B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrU.f___stdio_write) fc None m (seg_rom psegs)).

(** [__towrite(f)] at         (leaf, no frame): on a FILE without F_NOWR it sets
    rpos = rend = 0, wpos = wbase = buf, wend = buf + buf_size, mode |= mode - 1, returns 0.
    Stated over Ref/Exit.v's [file_cells] (proved in Ref/F_vfprintf.v, not a REF-STDIO item). *)
Definition towrite_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (flags mode : word) (wend wpos wbase writefn buf bufsize fd lbf : Z) (tail : list byte),
    rw_cells psegs m (bv_unsigned a0) (file_cells flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
    Z.land (bv_unsigned flags) 8 = 0 ->
    (0 <= buf) -> (buf + bufsize < 2^64) -> (0 <= bufsize) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned a0, bv_unsigned a0 + 232)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' (bv_unsigned a0) (file_cells flags (buf + bufsize) buf buf writefn buf bufsize fd mode' lbf tail))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrU.f___towrite) fc None m (seg_rom psegs)).

(* ================================================================= *)
(** ** §5 Consumer statements *)
(* ================================================================= *)

(* [DSL, pf] emit_printf_stmt (flush harness ossfuzz_adapter vprintf("%d\n") @n4        ) dropped: no such function on the DSL images. *)
Section Emit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).


  (** *** main's diagnostics: fprintf(stderr, fmt, arg) at         with a0 = __stderr_FILE,
      a1 = the format, a2 = the argument = Spec/Driver.s_diag d for the four formatted [d].
      Depth: fprintf 80 + vfprintf 368 + printf_core's PC_DEPTH. *)
  Definition FPRINTF_DEPTH : Z := 5632.

  Definition diag_args (d : diag_msg) (m : mem) (fmtp argw : word) (lo sp : Z) : Prop :=
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => A_FMT_usage | DCannotOpen _ => A_FMT_cannot_open | _ => A_FMT_read_error end)
        /\ exists slack : list byte,
             bytes_at psegs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (GLOBALS_TOP <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)
    | DTooBig => fmtp = Z_to_bv 64 A_FMT_too_big /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.

  Definition fprintf_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary
      /\ st' = st.

  Definition fprintf_diag_stmt : Prop :=
    forall (d : diag_msg)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      fwritex_stderr_stmt -> stdio_write_flush_stmt ->
      stderr_wfile m ->
      a0 = Z_to_bv 64 RSTDERR -> diag_args d m a1 a2 lo (bv_unsigned sp) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv psegs m -> frm0 fc ->
      implM psegs (s_diag (St:=St) d) st
            (fprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrU.f_fprintf) fc None m (seg_rom psegs)).
End Emit.
