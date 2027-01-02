(*                      (                                ; row AU_A23): NEW sibling of the placed ed.2, ed.1, one premise
   added,             route S (                     ;          's finding): module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.icopy_call_site_r2R. It is the placed
   D17b/DUAU/Tr2/Sites/icopy_call_site_r2.v ED.2          WORD FOR WORD (its header follows unchanged and still names the
   placed module), plus ONE premise right after `actx_siteA F -> fpA F RNG ->`:
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
   (the AU copy contract             needs it, l.133 / l.186; the arm has it, ArmStmtA l.668). The placed text stays
   unchanged. Statement only; no proof here. *)
(*                      (                                ; row AU_A23): AU SITE icopy_call_site_r2, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.icopy_call_site_r2. EDITION 2, SUPERSEDES           ONE premise added,
   `PenvA.penvA RNG m` at the GRANTED memory m / footprint RNG (zinl_grantA's outputs) right after the grant premise, because
   icopy_postA claims MemInvAc at m', which includes penvA, and no premise gave it (           's DU-twin audit,        /       ;
                ; the same edition as          's dcopy ed.3). Premise list APPROVED by             (      ) before
   this text was written. The inflateCopy call of AU ARM 23 (OP_INF_COPY) after its dsl_zalloc granted the 128-byte block, at the
   generality of the AU kit Sp/A_hputLS (          fae50d74): srep_defA / srep_infA / trepA / tfpA and hp free, the library view
   LibRepA.librepA over them; on success the copy is the PENDING stream of A_hputLS.librepPendA.
   Template:          's AU sites/au/dcopy_call_site_r2.v (        ), word for word except, and only, the differences between the
   DU twins du/icopy_call_site_r2 (4ea306d3) and du/dcopy_call_site_r2 (3b00d327):
   - K_DEF / ZO_def z ds / deflate_state -> K_INF / ZO_inf z ist / inflate_state (the slot premise; the success view
     A_hputLS.librepPendA (ZO_inf z dd));
   - the model: Api14.inflateCopy14_m in place of Api14.deflateCopy14_m (same zliftD row, same ImplA.implMDA / AFpZone.fpk form);
   - the ticks: mfA 2 and d_alloc_n d + 2 < 2^31 (ZI2_TICKS = 2 as du/icopy; 11-15 D17b/DP/Zi/ZiStmt2DP.v l.68), as literals;
   - the entry A_INFLATECOPY = AddrAU.f_inflateCopy; the names icopy_postA / icopy_call_site_r2_stmt / Section IcopyCallSiteA;
   - the stack constant ICOPY_STACK_A with its room lemma (below);
   - the grant is NOT restated: [zinl_grantA] is AU dcopy_call_site_r2's (   , one definition;                   ).
   The source word stays the slot fact (nthN slot (pws c) 0 = pv), as du/icopy; arm 23 proves it from want_inf's result.
   r2 AU code (symbol + offset): arm 23 calls dsl_zalloc, then inflateCopy at target_run+0x21c0 (return target_run+0x21c4) with
   a0 = s2 = the payload A + 16, a1 = s3 = the source's word; sp = ac_sp F. Statement only; no proof here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.   (* ed.2: penvA at the call memory *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_zallocA A_ksiteS LibRepA A_hputLS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zalloc_siteA_r2 dcopy_call_site_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module HL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.
Module LR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module DC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2.

(** inflateCopy's entry (r2 AddrAU) *)
Definition A_INFLATECOPY : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateCopy.
(** the stack an inflateCopy call uses below its sp. The r2 AU listing (                                ): inflateCopy opens
    112 bytes (`add sp,sp,-112` at inflateCopy+0x0); its calls are the zalloc hook (jalr a3 at +0x13c, +0x1c4), the zfree hook
    (jalr a2 at +0x1f4), __asan_memset (+0x150), __asan_memcpy (+0x2ac, +0x2c8, +0x430) and, on its trap paths only, the
    __asan_report_* calls. fa_zalloc_hook opens 32 bytes and reaches __interceptor_trampoline_malloc, whose budget is the AU heap
    interface's AsanW.ABase.AMALLOC_STACK (4096); the zfree hook tail-jumps to __interceptor_trampoline_free; __asan_memcpy opens
    2032 + 112 bytes on its copy path. Deepest chain: 112 + 32 + 4096 = 4240 bytes; the constant is generous (the proof may lower
    it), as AU dcopy's DCOPY_STACK_A. *)
Definition ICOPY_STACK_A : Z := 8192.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma ICOPY_STACK_A_room : ICOPY_STACK_A <= ARM_STACK_A.
Proof. unfold ICOPY_STACK_A, ARM_STACK_A. lia. Qed.

Section IcopyCallSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  (** A_hputLS's representations (LibRepA's Section variables), and hp *)
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (LR.librepA srep_defA srep_infA trepA tfpA).

  (** the post at inflateCopy's return (du's icopy_post): [dg] the granted D-state the call starts from, [m] its memory, [cg]
      V's cell record, [z] the source's z_stream scalars (the copy is filed as ZO_inf z dd), [hnv] the handle size, [pd] the
      copy's word; on success the copy is A_hputLS's pending stream *)
  Definition icopy_postA (F : actxA) (dg : DS) (m : mem) (cg : vmc) (z : zstrm) (hnv pd : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : (option inflate_state * Z) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(res, d1) := r in let '(od, rcv) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (MState.ret_pc x1) fc' None m' (PropExec.seg_rom psegs)
        /\ FP.frm0 fc' /\ -2^31 <= rcv < 2^31
        /\ dinv d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 2 dg d1
        /\ presFA AI F (winVA F) m m'
        /\ match od with
           | Some dd => rcv = Z_OK
                        /\ exists nb : list (N * (aptrA * Z)),
                             MemInvAc (HL.librepPendA srep_defA srep_infA trepA tfpA (ZO_inf z dd) pd hnv nb) hp AI glob_shzA
                               F RNG' d1 s' m' cg
           | None => rcv <> Z_OK /\ MemInvAc LIB hp AI glob_shzA F RNG' d1 s' m' cg
           end.

  (** THE SITE: inflateCopy(A + 16, pv) at sp = ac_sp F after arm 23's dsl_zalloc granted the 128-byte block at [A]
      (AU dcopy's zinl_grantA with n = 112; entry memory [m0] / state [s0], granted memory [m] / state [s] / footprint [RNG]),
      the source stream in slot [slot] of [d] at word [pv] (du/icopy's statement, the AU forms above) *)
  Definition icopy_call_site_r2_stmt : Prop :=
    forall (F : actxA) (d : DS) (s0 s : PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m0 m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (p : aptrA) (A pv hnv : Z) (slot : N) (z : zstrm) (ist : inflate_state)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG ->
      (* r2R (            route S): the arm's reservation fact, which Sp/A_copyCS needs (l.133 / l.186) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      DC.zinl_grantA srep_defA srep_infA trepA tfpA hp AI glob_shzA F d s0 c LA LBL m0 (ac_sp F) 112 errv s RNG m p A ->
      (* ed.2 (                  ): the environment cells at the call memory, which icopy_postA's MemInvAc needs *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m ->
      ab3_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (DSt.d_cfg d) <= ac_pay F ->
      ac_pay F + zlength (DSt.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) ->
      dinv d -> DSt.d_pc d <= DSt.d_fe d -> DSt.d_alloc_n d + 2 < 2^31 ->
      (slot < 16)%N -> nthN slot (DSt.d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} ->
      nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; ICOPY_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ICOPY_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m hk ist)
                (ZA.zgrantA d p (16 + 112))) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ icopy_postA F (ZA.zgrantA d p (16 + 112)) m (set_arena c A (mv_live c + (16 + 112))) z hnv (A + 16)
                          x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (A + 16)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_INFLATECOPY) fc None m (PropExec.seg_rom psegs)).
End IcopyCallSiteA.
