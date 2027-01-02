(*                      (                      phase 2,                    /       ; api r2         , ASan+UBSan pin         ,
   lps         ): D17b/DUAU/Tr2/AsanW/F_printf_iface3.v =               r10 (                         , TOOLS         ; its output is byte-identical to
   r9's) of the placed DUA r2 text                                      (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA -> AddrAU,
   DAImg -> DAUImg; REVIEW lines 1: REVIEW-GOT AddrAU.a_printf_core_3 is the .rodata label of musl's printf prefix, not a .got cell; its 9 bytes "-+   0X0x" are checked by content on the AU image (                   ). The walks are kernel-checked against the AU image. The ASan headers follow. *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/F_printf_iface3.v (replay-free) to D17b/DUA/Tr2/AsanW/F_printf_iface3.v = relabel_a1 + repath_a1 (4 symbol +
   offset relabels) and printf_core_stmt3's statement literals by the names F_printf_iface's port gave them (approved by
                    ): the FILE window [AddrAU.d__ZN6__asanL17kSuppressionTypesE, AddrAU.d___asan_shadow_memory_dynamic_address),
   the buffer floor AddrAU.d___abort_lock, musl's printf prefix AddrAU.a_printf_core_3 (also in a comment). *)
(* reloc14 adfe34f4a192001950d42c1499e9f92c *)
(* mmap-port ((d), printf on ASan): the three-region sink of DU/Pf/F_printf_iface's Section Sink3 in the footprint form
   of AsanW/F_printf_iface's Section Sink, over Common/PrintfL's model (%ld / %lu: PA_li / PA_lu). The third region
   [D, D + DS) is the string a vsnprintf sink writes (DU/Pf's design); like the sink buffer it carries a clean region
   RDst (its shadow is zero: the sink's copies into it pass ASan's checks) and a footprint range. The constants
   (OUT_DEPTH, PC_DEPTH, STATIC_SPLIT, the out / fmt_fp / printf_core pcs) and sink_flags_stmt / topok_stmt are
   AsanW/F_printf_iface's. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit StdioFiles MonadF RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_printf_iface F_pop_argL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

Section Sink3.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z).
  Variables (RB RDst : region).      (* the sink buffer's and the third region's clean regions *)
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

  Definition SR3 : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS); (D, D + DS)].

  Definition sink_frame_stmt3 : Prop :=
    forall (W : list (Z * Z)) (m m' : mem) (st : St),
      SINK m st -> munch W m m' -> wmono asegs m m' ->
      Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv) W ->
      Forall (fun iv => snd iv <= B \/ B + BS <= fst iv) W ->
      Forall (fun iv => snd iv <= D \/ D + DS <= fst iv) W ->
      SINK m' st.

  Definition out_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch ((lo, bv_unsigned sp) :: SR3) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at asegs m' S (zb bs).

  Definition out_stmt3 : Prop :=
    forall RNG (rs : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      SINK m st ->
      bytes_at asegs m (bv_unsigned a0) (zb bs) ->
      Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) ->
      a2 = Z_to_bv 64 Fp ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - OUT_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv asegs m ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) -> (D + DS <= lo \/ bv_unsigned sp <= D) ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= Fp \/ Fp + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= B \/ B + BS <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= D \/ D + DS <= bv_unsigned a0) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rs -> inreg rs (bv_unsigned a0) (zlength bs) -> rclean m RB -> inreg RB B BS -> rclean m RDst -> inreg RDst D DS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) -> rng RNG Fp 232 -> rng RNG B BS ->
      rng RNG D DS ->
      rrng RNG rs -> rrng RNG RB -> rrng RNG RDst ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (OUT bs) st
            (out_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f___fwritex) fc None m (seg_rom asegs)).

  Definition fpcall_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch ((lo, bv_unsigned sp) :: SR3) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary.

  Definition fpcall_stmt3 (c : Z * Z * Z * Z * Z) : Prop :=
    let '(y, w, p, fl, t) := c in
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word),
      SINK m st ->
      y = bv_unsigned a1 + 2^64 * bv_unsigned a2 ->
      a0 = Z_to_bv 64 Fp -> a3 = Z_to_bv 64 w -> a4 = Z_to_bv 64 p -> a5 = Z_to_bv 64 fl -> a6 = Z_to_bv 64 t ->
      bv_unsigned a7 <> 5 ->
      (-2^31 <= w <= 1) -> (-2^31 <= p < 2^20) -> (0 <= fl < 2^32) -> (0 <= t < 256) -> Z.lor t 32 <> 97 ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FMT_FP_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary ->
      mem_inv asegs m -> frm0 fc ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) -> (D + DS <= lo \/ bv_unsigned sp <= D) ->
      (KHIGH <= lo) -> ashenv m -> rclean m RB -> inreg RB B BS -> rclean m RDst -> inreg RDst D DS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 232 -> rng RNG B BS -> rng RNG D DS ->
      rrng RNG RB -> rrng RNG RDst ->
      implAM RNG (OUTFP y w p fl t) st
            (fpcall_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f_fmt_fp) fc None m (seg_rom asegs)).

  (** the argument slots (AsanW/F_printf_iface.arg_ok), the %s strings also outside the third region, and the 64-bit
      cases of PrintfL *)
  Definition arg_ok3 (RNG : footprint) (m : mem) (lo sp ap : Z) (slot : word) (a : parg) : Prop :=
    match a with
    | PA_s s => exists slack : list byte,
        bytes_at asegs m (bv_unsigned slot) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256) s
        /\ ((- (bv_unsigned slot + zlength s + 1)) mod 8 <= zlength slack)
        /\ 0 < bv_unsigned slot
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= ap \/ ap + 8 <= bv_unsigned slot)
        /\ (bv_unsigned slot + zlength s + 1 <= 2^47)
        /\ (bv_unsigned slot + zlength s + 1 + zlength slack <= D \/ D + DS <= bv_unsigned slot)
        /\ rng RNG (bv_unsigned slot) (zlength s + 1 + zlength slack)
        /\ exists r : region, rclean m r /\ inreg r (bv_unsigned slot) (zlength s + 1) /\ rrng RNG r
    | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
    | PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
    | PA_g d => bv_unsigned slot = d
    | PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
    | PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
    end.
  Fixpoint args_ok3 (RNG : footprint) (m : mem) (lo sp ap : Z) (slots : list word) (args : list parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => arg_ok3 RNG m lo sp ap w a /\ args_ok3 RNG m lo sp ap slots' args'
                    end
    end.

  Definition printf_core_post3 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (AP lo : Z) (canary : word) (m : mem) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch ((lo, bv_unsigned sp) :: (AP, AP + 8) :: SR3) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells asegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX).

  (** printf_core(f, fmt, ap, nl_arg, nl_type) with the three-region sink: AsanW/F_printf_iface.printf_core_stmt's
      premises, plus DU's third-region layout (below the stack / below the va area / above it) and its clean region
      and footprint range. The format and musl's prefix string (AddrAU.a_printf_core_3) have separate clean regions, rfmt and
      rpfx: instrumented globals lie between them *)
  Definition printf_core_stmt3 : Prop :=
    forall RNG (rstk rfmt rpfx : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word)
           (fmt : list Z) (VA i : Z) (slots : list word) (args : list parg),
      SINK m st ->
      bytes_at asegs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      a0 = Z_to_bv 64 Fp ->
      rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
      va_area m VA slots -> 0 <= i -> args_ok3 RNG m lo (bv_unsigned sp) (bv_unsigned a2) (skipn (Z.to_nat i) slots) args ->
      Forall fpcall_stmt3 (fp_calls (length fmt) fmt args) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) -> (0 <= BS) ->
      ((AddrAU.d__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= AddrAU.d___asan_shadow_memory_dynamic_address) \/ (bv_unsigned a2 + 8 <= Fp /\ Fp + 232 <= VA)) ->
      ((AddrAU.d___abort_lock <= B /\ B + BS <= lo) \/ (bv_unsigned a2 + 8 <= B /\ B + BS <= VA)) ->
      (0 <= DS) ->
      ((AddrAU.d___abort_lock <= D /\ D + DS <= lo) \/ (bv_unsigned a2 + 8 <= D /\ D + DS <= VA)
        \/ (bv_unsigned a2 + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47)) ->
      (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
      rclean m rfmt -> inreg rfmt (bv_unsigned a1) (zlength fmt) -> rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 ->
      rclean m RB -> inreg RB B BS -> rclean m RDst -> inreg RDst D DS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a2) 8 -> rng RNG VA (8 * zlength slots) ->
      rng RNG Fp 232 -> rng RNG B BS -> rng RNG D DS -> rng RNG (bv_unsigned a1) (zlength fmt) ->
      rrng RNG rstk -> rrng RNG rfmt -> rrng RNG rpfx -> rrng RNG RB -> rrng RNG RDst ->
      implAM RNG (printf_model OUT OUTFP fmt args) st
            (printf_core_post3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned a2) lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrAU.f_printf_core) fc None m (seg_rom asegs)).
End Sink3.

(** the validating pass printf_core(0, fmt, &ap2, nl_arg, nl_type) (AsanW/F_printf_iface.printf_core1_stmt) over PrintfL's
    pass1_ok *)
Definition printf_core1_stmt3 : Prop :=
  forall RNG (rstk rfmt : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (canary : word) (fmt : list Z),
    bytes_at asegs m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
    pass1_ok fmt = true ->
    a0 = Z_to_bv 64 0 ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) ->
    ssp_cells m canary -> mem_inv asegs m ->
    (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) ->
    (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= 2^64) ->
    (KHIGH <= lo) -> ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rfmt -> inreg rfmt (bv_unsigned a1) (zlength fmt) ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a1) (zlength fmt) -> rng RNG (bv_unsigned a2) 8 ->
    rrng RNG rstk -> rrng RNG rfmt ->
    evtF asegs RNG (printf_core1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f_printf_core) fc None m (seg_rom asegs)).

End CANSEC1.
