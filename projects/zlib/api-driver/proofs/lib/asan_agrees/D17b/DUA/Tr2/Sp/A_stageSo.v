(*                      (api r2         , ASan pin         , lps         ;                       ,              row A_stageSo):
                               = the r2 twin (            same base name, same names) of                                
   (replay-free by grep -c), STATEMENT ONLY. Made by           's                    (7 From lines, 2 qualified names: the r2
   ASan vocabulary D17b/DUA/Tr2/{AsanW, D6A, RTlsA, ArmStmtA} and the r2 library twins D17b/DUA/Tr2/Sp/{A_minvA, A_hsiteA,
   A_ksiteS}) and                           (this header; the 11-15 absolute address in the comment below written as the
   symbol). r2 code check (                        , the r2 ASan pin): stage_bytes (AddrA.f_stage_bytes, AddrA.fz_stage_bytes
   = 524 bytes, as 11-15) has the 48-byte frame (stage_bytes+0x0 add sp,sp,-48; ra at +40), reads the choice byte through
   V's cursor with the shadow checks, picks by the byte mod 3 (stage_bytes+0xa0 .. +0xc4), and calls dsl_hget
   (stage_bytes+0xd8), dsl_u16 (+0x100), dsl_take (+0x1a8) and __asan_memcpy (+0x1c0) and nothing that allocates: the
   statement's STAGE_STACK_A = 48 + 4096 and its post carry unchanged. No statement line changed. *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the premise `sp <= ac_sp F` is `sp <= ac_sp F - 32`. A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                               *)
(* reloc14 29196ef6c198ba48a67e61fbfc998f9f *)
(*         (ASan stage site, r1 STATEMENT             r0          FITS (                ) with s' = s added; claim       ,
             ACK       ; r2         STAGE_STACK_A = 48 + 4096, the copy's __asan_memcpy window at sp - 48 - 4096, which
   the proof meets in the post's munch; r3         a non-empty program and 4096 bytes of room above ac_lo, see the
   statement): stage_siteAo_stmt, the ASan
   twin of        's                                 an arm calls stage_bytes(V, D, cap_i, kind), the model's stageD,
   with D the pointer in scratch buffer i's cell. On ASan stage_bytes (11-15: AddrA.f_stage_bytes, 524 bytes, frame 48) reads the choice
   byte through V's cursor (the V cells' shadow checked), then: pick 0 (kind <> 0) dsl_hget's entry bytes with
   __asan_memcpy; pick 1 dsl_take into D; else dsl_bounded(cap) and that many xorshift bytes stored into D one by one,
   each store's shadow checked. It never allocates.
   What differs from U, as           asked (      ):
   - the OPENED invariant, as       's note_siteAo: A_minvA.MemInvAo at LA / LBL / errv in, the same LA / LBL / errv
     out (an arm keeps naming its arena blocks across the stage);
   - no aresv_ok premise (no allocation);
   - the footprint form (D6A/ImplA.implMDA over RNG, fp_le RNG RNG' in the post), as the other ASan sites;
   - on ASan the scratch cells are separate globals (ArmStmtA.scratch_okA): scr_cellA i.
   The post keeps U's: back at ra with a0 = |inb|, callee-saved / sp / gp / tp kept; the model facts (dkeepA, mfA 0,
   dinv); the staged bytes at D; the writes (V's cursor and rng words, the buffer, the site's stack); presFA over winVA.
   Statement only; the proof is        's DUA/Sp/A_stageA.v. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_STAGE : Z := AddrA.f_stage_bytes.
(** the site's stack below the caller's sp: stage_bytes' 48-byte frame and its deepest callee, __asan_memcpy's
    runtime window (D6A/Callee6a.AM_STK = 4096) below it (r2: 4096 did not cover that window; dsl_take's 64, dsl_hget's
    16 and dsl_u16's lie inside) *)
Definition STAGE_STACK_A : Z := 48 + 4096.
(** scratch buffer i's cell (on ASan sc_in, sc_out and sc_dict are separate globals) and its capacity (U's scr_cap) *)
Definition scr_cellA (i : nat) : Z :=
  match i with O => AddrA.d_sc_in | 1%nat => AddrA.d_sc_out | _ => AddrA.d_sc_dict end.
Definition scr_capA (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.

Section StageSiteAo.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  #[local] Abbreviation MINVO := (MemInvAo librep hp AI glob_shzA).

  (** the site's post: back at ra, a0 = |inb|; the invariant at the model's D-state over a V record with the same
      handles and arena head, at the caller's LA / LBL / errv; the model's facts; the staged bytes at D; the writes *)
  Definition stage_postAo (F : actxA) (d : DS) (c : vmc) (LA LBL : list ablk3) (errv : word) (m : mem) (sp D cap : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : list Z * DS) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint)
      (ms' : machine_state) : Prop :=
    let '(inb, d') := r in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zlength inb)) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINVO F RNG' d' s' m' c' LA LBL errv /\ mv_h c' = mv_h c /\ mv_arena c' = mv_arena c
      /\ dkeepA d d' /\ mfA 0 d d' /\ dinv d'
      /\ zlength inb <= cap /\ Forall (fun b => 0 <= b < 256) inb /\ bytes_at psegs m' D (to_bytes inb)
      /\ presFA AI F (winVA F) m m'
      /\ munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - STAGE_STACK_A, sp)] m m'
      /\ wmono psegs m m'.

  (** THE STATEMENT: stage_bytes(V, D, cap_i, kind) from an arm whose call sp lies in the arm's stack, D = the pointer
      in scratch buffer i's cell, the invariant opened at LA / LBL / errv.
      r3 (       ,       , found by the proof): two premises. (1) A non-empty program, as A_hsiteS / A_ksiteS take it
      (ArmReadA.rd_pre_ofA asks for it; an arm has it from arm_roomA). (2) The call sp leaves 4096 bytes above ac_lo
      below the site's stack: the arm footprint (A_minvA.warmA) keeps stack writes at or above ac_lo + 4096 *)
  Definition stage_siteAo_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (i : nat) (D kind sp : Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVO F RNG d s m c LA LBL errv -> dinv d -> 0 < zlength (d_prog d) ->
      (i < 3)%nat -> rw_cells psegs m (scr_cellA i) [C8 (wz D)] -> 0 <= D < 2^64 ->
      (kind = K_RAW \/ kind = K_ZBUF) ->
      ac_sp F - ARM_STACK_A + 4096 + STAGE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (stageD (St:=PStateA) (ptr:=aptrA) (scr_capA i) kind d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' /\ s' = s
                              /\ stage_postAo F d c LA LBL errv m sp D (Z.of_N (scr_capA i))
                                   x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz D) (wz (Z.of_N (scr_capA i)))
                 (wz kind) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_STAGE) fc None m (seg_rom psegs)).
End StageSiteAo.
