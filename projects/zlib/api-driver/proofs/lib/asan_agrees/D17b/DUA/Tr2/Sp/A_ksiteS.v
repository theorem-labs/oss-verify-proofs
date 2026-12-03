(*                      (api r2         , ASan pin         , lps         ;                      ,              row A_ksiteS):
                              = the r2 twin (            same base name, same names: mfA, keepA_postA, keep_siteA_stmt) of
           D17b/DUA/Sp/A_ksiteS.v, STATEMENT ONLY. Text:           's relabelled base relabel/e7 (replay-free by grep -c;
                 the r2 ASan vocabulary D17b/DUA/Tr2/{AsanW, D6A, RTlsA, ArmStmtA} and      's D17b/DUA/Tr2/Sp/A_minvA) and
   this header (                        ). r2 code check (                 ,                       , the r2 ASan pin): keep
   (AddrA.f_keep) has the 48-byte frame (keep+0x0 add sp,sp,-48), returns at once on n = 0 (keep+0x1c), asks dsl_zalloc
   for n' = min(n, 8192) (keep+0x30 .. +0x44), returns on a refusal (keep+0x48), copies with __asan_memcpy (keep+0x58)
   and tail-jumps to dsl_hput (keep+0x88), whose frame is 64 bytes (dsl_hput+0x0): the statement's stack premise
   (keep's 48, dsl_hput's 64 and a destructor) and its post carry unchanged. No statement line changed. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the statement gains the premise `sp <= ac_sp F - 32` after the frame's equation. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A). *)
(* reloc14 75d0bc7f16dbb4b6eed7c7f4aee43935 *)
(*           (ASan family (c), r1 STATEMENT           , over ArmStmtA r11: the context premise is actx_siteA, as for every
   site an arm calls (              ); r0 STATEMENT           ): the ASan twin of              's keep_siteA_stmt: an arm calls
   keep(V, kind, p, n), the model's keepD. On ASan keep ([a1115]) is a real function: n = 0 returns at once; otherwise
   it asks dsl_zalloc for n' = min(n, 8192) bytes, returns if refused, else copies the bytes with __asan_memcpy and
   tail-jumps to dsl_hput(V, kind, q, n').
   What differs from U:
   - the footprint form (D6A/ImplA.implMDA over RNG, fp_le RNG RNG' in the post), as A_sitesA.zalloc_siteA and
     A_hsiteS.hput_siteA_stmt;
   - the arm hands over its OPENED invariant (A_minvA.MemInvAo with LA LBL errv named);
   - the model is keepD over the ASan allocator (amallocD RESV, afreeD), whose destructors are ZArmsD's zkillD_def /
     zkillD_inf over the same allocator;
   - the post: MemInvAc at RNG', presFA over winVA, and U's keep-fix writability over the caller's blocks and the entry
     arena (no global wmono: an allocator call keeps writability only on its client addresses);
   - [mfA]: ArmKitP.mf over the ASan pointers.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_KEEP : Z := AddrA.f_keep.

(** what an arm's library step may change in the D-state (DslSpec/ArmKitP.mf over the ASan pointers) *)
Record mfA (k : Z) (d d' : DS) : Prop := mkMfA {
  mfa_prog : d_prog d' = d_prog d;  mfa_cfg : d_cfg d' = d_cfg d;  mfa_op_off : d_op_off d' = d_op_off d;
  mfa_fe : d_fe d' = d_fe d;  mfa_repeats : d_repeats d' = d_repeats d;  mfa_terse : d_terse d' = d_terse d;
  mfa_step_max : d_step_max d' = d_step_max d;  mfa_budget : d_budget d' = d_budget d;  mfa_steps : d_steps d' = d_steps d;
  mfa_n_ok : d_n_ok d' = d_n_ok d;  mfa_n_liberr : d_n_liberr d' = d_n_liberr d;  mfa_n_skip : d_n_skip d' = d_n_skip d;
  mfa_saw : d_saw_liberr d' = d_saw_liberr d;  mfa_last_rc : d_last_rc d' = d_last_rc d;  mfa_n_chk : d_n_chk d' = d_n_chk d;
  mfa_n_fail : d_n_fail d' = d_n_fail d;  mfa_failed : d_failed d' = d_failed d;  mfa_alloc_base : d_alloc_base d' = d_alloc_base d;
  mfa_sched32 : d_sched32 d' = d_sched32 d;
  mfa_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k;
  mfa_pc : d_pc d <= d_pc d' <= d_fe d;
  mfa_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + 239 * k;
  mfa_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  mfa_out : exists new, d_out d' = new ++ d_out d;
  mfa_arena : exists new, d_arena d' = new ++ d_arena d;
  mfa_arena_calls : (d_arena_calls d <= d_arena_calls d')%N }.

Section KsiteS.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the keep site's post: back at the arm's return address (dsl_hput's ret, or keep's own on the two early exits)
      with the arm's sp, gp, tp and callee-saved registers; the invariant closed at the model's D-state; the arm's frame
      cells intact; the arm-level preservation; the model frame; the writable addresses of the caller's blocks and the
      entry arena kept writable *)
  Definition keepA_postA (F : actxA) (d : DS) (m : mem) (LA : list ablk3) (sp : Z) (frame : list cell)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : unit * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' =>
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MemInvAc librep hp AI glob_shzA F RNG' (snd r) s' m' c' /\ rw_cells psegs m' sp frame
        /\ presFA AI F (winVA F) m m' /\ dinv (snd r) /\ mfA 0 d (snd r)
        /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
              wview psegs m' (wa a) <> None).

  Definition keep_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (kind : Z) (bs : list Z) (psrc : Z) (bsrc : ablk3)
           (sp : Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> dinv d ->
      0 < zlength (d_prog d) -> d_pc d <= d_fe d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      (* the arm's frame: its cells at sp, up to target_run's sp; room below for keep's 48 bytes, dsl_hput's 64 and a
         destructor, or for dsl_zalloc's window *)
      rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A + 64 + 48 <= sp ->
      (* the bytes: in a heap block of the list, past its 16-byte header *)
      (kind = K_RAW \/ kind = K_ZBUF) -> Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      bytes_at psegs m psrc (to_bytes bs) -> In bsrc (ac_lb F ++ LA ++ LBL) ->
      ab3_addr bsrc + 16 <= psrc -> psrc + zlength bs <= ab3_addr bsrc + ab3_size bsrc ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (@keepD PStateA aptrA (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ keepA_postA F d m LA sp frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegs)).
End KsiteS.
