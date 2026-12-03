(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A_hsiteS.v (md5                                 ); names kept (   (c)); module paths by                  
   Statement module: over the r2 ASan vocabulary (          , D17b/DUA/Tr2); nothing else changed. *)
(* s5 (      ,                 ),             Orig/ OWNER EDITION r0 over the mover's twin (kept beside as .source;
               's word, written after its clock            the no-patch edition is mine): [hput_siteA_stmt] GAINS ONE PREMISE, after the
   frame's equation: `sp <= ac_sp F - 32`. Forced by ArmStmtA r4 (the conjunct is `ac_sp F - 32 <= al_top`): the
   site's proof needs the call's sp below al_top (the callee's stack footprint comes from fpA's first clause), and
   the frame's equation alone no longer gives it. A caller closes it by `lia` from where its sp stands (at or
   below ac_s1 F = ac_sp F - 704). Nothing else differs. *)
(* reloc14 89fdecd5c69f84d5ce6ed423b3dbb4d6 *)
(*           (ASan family (c), r1 STATEMENT           , over ArmStmtA r11: the context premise is actx_siteA, as an arm calls
   the site with dsl_step's own fake frame among ac_fk (              ); nothing else changed;
   r0 STATEMENT           ): the ASan twin of              's hput_siteA statement: an arm
   files a raw / zbuf byte block, already copied into the arena's head block, with dsl_hput(V, kind, head + 16, n). On
   ASan the arms reach it directly (dsl_step's call at [a1115]) and through keep ([a1115], its tail jump).
   What differs from U:
   - the footprint form: D6A/ImplA.implMDA over RNG, the end's footprint RNG' with fp_le RNG RNG';
   - the arm hands over its OPENED invariant (A_minvA.MemInvAo, the witnesses LA LBL errv named, as A_sitesA.zalloc_siteA
     takes it), so no arena_chain premise names LA again;
   - dsl_hput's ASan body (HZ4, DUA/Sp/A_hputA) reads the op byte through the payload's shadow, so the program is
     non-empty (the spine dispatches only with pc < fe);
   - the post: presFA over winVA in place of presU, MemInvAc at RNG' (with ArmStmtA r10's V hull);
   - the destructors: ArmStmtA.kill_stmtA instances (Section hypotheses of the proof, as U's AM_KILL_DEF / AM_KILL_INF).
   Statement only; the proof is DUA/Sp/A_hsiteA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require A_hputA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the arena blocks a filed byte payload may live in: all but the four scratch blocks (U's pay_arena) *)
Definition pay_arenaA (LA : list ablk3) : list ablk3 := firstn (length LA - 4) LA.
(** the new handle entry *)
Definition hput_eA (kind : Z) (o : zobj) (n : Z) : handle zobj := {| h_kind := kind; h_p := Some o; h_n := n |}.
(** dsl_u8's run on the D-state (ArmD/A26D.u8D, whose D-state has U's pointers) *)
Definition u8DA (d : DS) : Z * DS :=
  if d_fe d <=? d_pc d then (0, d) else (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1)).

Section HsiteS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).

  (** the hput site's post: back at the arm's return address with the arm's sp, gp, tp and callee-saved registers; the
      invariant closed at the filed D-state; the arm's frame cells intact; the arm-level preservation; the slot the model
      chose; the destructor's D-state [dk] (= the cleared one when the slot held no stream); the writable addresses of
      the caller's blocks and the entry arena kept writable (U's keep fix A) *)
  Definition hputA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list cell) (kind : Z)
      (o : zobj) (n : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : N * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' d' s' m' c' /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m'
        /\ slot = Z.to_N (fst (u8DA d) mod 16)
        /\ kill_frame (hclr slot (snd (u8DA d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_eA kind o n)) /\ dinv d'
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None).

  Definition hput_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (o : zobj) (bs : list Z) (pb : aptrA) (tsz : Z)
           (ar : list (aptrA * Z)) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list ablk3) (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) ->
      (* the arm's frame: its cells at sp, up to target_run's sp; room for dsl_hput's frame and a destructor below *)
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F ->
      sp <= ac_sp F - 32 ->   (* s5, with ArmStmtA r4: ONE PREMISE MORE (the call's sp below al_top) *)
      sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 <= sp ->
      (* the block: raw or zbuf bytes, in the arena's head block's payload *)
      ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
      d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
      bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
      (* no library payload word points into the head block, and no occupied slot holds its payload word (U's LibRepU
         revision           ; callers: the dsl_zalloc that granted the head) *)
      (forall (j : N) (ob : zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
          ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
      (4 <= length ar)%nat ->
      (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
      (* route X (U,           ): the library before the head's grant, at the same table *)
      librep m0 d0 ps0 (tl LA) LBL0 -> d_t d0 = d_t d ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (DslPrimD.dsl_hput DslZlib.Lz KILLDA kind (Some o) (zlength bs) d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ hputA_postA F d m LA sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz (mv_arena c + 16))
                 (wz (zlength bs)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_hputA.A_DSL_HPUT) fc None m (seg_rom psegs)).
End HsiteS.
