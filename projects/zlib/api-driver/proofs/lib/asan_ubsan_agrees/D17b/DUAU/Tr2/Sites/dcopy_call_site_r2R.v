(*                      NEW sibling of the placed dcopy_call_site_r2 ed.3         , ed.1, one premise added (aresv_ok),            
   route S (                     ;                                 ): D17b/DUAU/Tr2/Sites/dcopy_call_site_r2R.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2R. The placed ed.3 text word for word plus ONE premise,
   right after `actx_siteA F -> fpA F RNG ->`: `AMalloc_iface.aresv_ok (ac_L F) RESV` (         's finding, via            
              the AU copy contract Sp/A_copyCS takes aresv_ok L RESV (l.133) and no premise of ed.3 mentions RESV; the arm has
   it, ArmStmtA l.668). The placed dcopy_call_site_r2 stays unchanged. The names inside (Section DcopyCallSiteA,
   dcopy_call_site_r2_stmt, ...) are ed.3's; the module path tells the two apart.
   The placed ed.3's header follows unchanged, for its history (it describes the placed module):
   ed.3 adds ONE premise and changes
   nothing else: PenvA.penvA RNG m at the GRANTED memory m (           's        audit, two checkers: both branches of the post
   claim MemInvAc .. F RNG' .. m', whose last conjunct is PenvA.penvA RNG' m' (ArmStmtA.v l.247), and no premise of ed.2
   supplied it; zinl_grantA / zsite_commonA give no ashenv / ssp cells / rclean RBstdout). The form is igethdr_siteA_r2's
   (l.208). penvA RNG m = penvA_m m /\ penvA_rng RNG (PenvA.v l.159). At the granted memory m, not at m0 (           
         ): every penvA_m transport lemma (Sp/A_ksiteA.penvA_m_zkeepA l.265, ...) needs AHEAPa at both memories, and this
   statement gives AHEAPa only at m (zinl_grantA's conjunct). penvA at the granted memory m; the site's proof carries
   penvA_m from m to m' (the callee's post gives AHEAPa at both).
   ed.2 header (                                ;                     "the AU twin of
   sites/du/dcopy_call_site_r2, same base name, arm-level; do not carry over 11-15 A_copyCS";         "state it over A_hputLS,
   no second home for the library-stream hput (   ); MemInvAo in / MemInvAc out as 11-15; add DCOPY_STACK_A with its room
   lemma"): AU SITE dcopy_call_site_r2, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2.
   The deflateCopy call of AU ARM 12 (OP_DEF_COPY) after its dsl_zalloc granted the 128-byte block, at the generality of the
   AU kit Sp/A_hputLS (          fae50d74): the representations srep_defA / srep_infA / trepA / tfpA and hp free, the library
   view LibRepA.librepA over them (RA-1: the AU arms take the site at LIB / hpA). On success the copy is the PENDING stream of
   A_hputLS.librepPendA (the view A_hputLS.hput_siteLA_stmt files; 11-15 A_defcopyA.v l.168 / 209 PI / HPUT).
   Template: sites/du/dcopy_call_site_r2.v (        ), word for word except, and only, what the AU build forces:
   - the grant: [zinl_grantA] = au/zalloc_siteA_r2's success branch (zallocA_siteA_post, true case) without the register file,
     as du's zinl_grantP is du/zalloc_siteA_r2's (here stated, as no AU icopy site exists yet; one definition,    );
   - the model at the ASan allocator under the footprint: ImplA.implMDA RNG (ZHooksD.zliftD (amallocD RESV) afreeD req_fa G0
     (fun hk => Api14.deflateCopy14_m hk ds) (zgrantA d p 128)), the 11-15 AU form (Both DUA/Sp/A_copyCS.v l.163), and in the post
     AFpZone.fpk (A_copyCS.v l.89);
   - actx_siteA / fpA in place of pactx_ok; MemInvAc in place of MemInvPc; presFA AI over winVA in place of presP over winVP;
     A_ksiteS.mfA in place of mf; RTlsA.RATP_A; A_DEFLATECOPY = AddrAU;
   - the success view: A_hputLS.librepPendA (ZO_def z dd) pd hnv nb in place of du's     pend_laws (one home,    );
   - the stack room as one premise an arm discharges from MemInvAc: StackA.stk_shz0 at ac_sp F over DCOPY_STACK_A, with
     DCOPY_STACK_A_room (see below);
   - no frame-cells conjunct: on AU, V lives in target_run's fake frame and presFA AI F (winVA F) keeps every stack byte at or
     above sp outside V together with its writability, which is what du's frame conjunct says there.
   ZD ticks = 5 as du's ZD_TICKS (11-15 D17b/DP/Zd/ZdStmtDP.v l.86), written as the literal (no second constant,    ).
   r2 AU code (symbol + offset): arm 12 calls dsl_zalloc, then deflateCopy at target_run+0xe3c (return target_run+0xe40) with
   a0 = A + 16, a1 = the source's word; sp = ac_sp F. Statement only; no proof here. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.   (* ed.3: penvA (      's        ), qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_zallocA A_ksiteS LibRepA A_hputLS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.
Module HL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.
Module LR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module MI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.

(** deflateCopy's entry (r2 AddrAU) *)
Definition A_DEFLATECOPY : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy.
(** the stack a deflateCopy call uses below its sp. The r2 AU listing (          dis/deflateCopy_au.dis and its callees):
    deflateCopy opens 192 bytes (`add sp,sp,-192` at deflateCopy+0x0); its calls are the zalloc hook (jalr a3 at +0x1a8,
    +0x20c, +0x258, +0x2b0, +0x31c), the zfree hook (jalr a2, +0x6c4 .. +0x770), __asan_memcpy (+0x1d4 .. +0x650) and, on
    its trap path only, __asan_report_store8. fa_zalloc_hook opens 32 bytes and calls tramp_alloc_raw_malloc, a tail jump to
    __interceptor_trampoline_malloc, whose budget is the AU heap interface's AsanW.ABase.AMALLOC_STACK (4096);
    fa_zfree_hook opens no frame and tail-jumps to __interceptor_trampoline_free; __asan_memcpy opens 2032 + 112 bytes on
    its copy path. Deepest chain: 192 + 32 + 4096 = 4320 bytes; the constant is generous (the proof may lower it). *)
Definition DCOPY_STACK_A : Z := 8192.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma DCOPY_STACK_A_room : DCOPY_STACK_A <= ARM_STACK_A.
Proof. unfold DCOPY_STACK_A, ARM_STACK_A. lia. Qed.

Section DcopyCallSiteA.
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
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LIB := (LR.librepA srep_defA srep_infA trepA tfpA).

  (** the granted outcome of dsl_zalloc as an arm holds it: au/zalloc_siteA_r2's zallocA_siteA_post, true case, body word for
      word, without the register file (du: du/icopy_call_site_r2.zinl_grantP over du/zalloc_siteA_r2) *)
  Definition zinl_grantA (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem) (sp n : Z) (errv : word)
      (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m' : mem) (p : aptrA) (A : Z) : Prop :=
    ZS.zsite_commonA AI glob_shzA F s s' d LA LBL sp m m' errv
    /\ vhull_okA RNG' m' (V_A F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A (16 + n) /\ DSt.d_live d + (16 + n) <= 4194304
    /\ VAT psegs m' (V_A F) (set_arena c A (mv_live c + (16 + n)))
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (ZA.zgrantA d p (16 + n)) (set_arena c A (mv_live c + (16 + n)))
    /\ vm_wf (ZA.zgrantA d p (16 + n))
    /\ arena_chain psegs m' A (DSt.d_arena (ZA.zgrantA d p (16 + n))) ((p, A, 16 + n) :: LA)
    /\ scratch_okA m' (ZA.zgrantA d p (16 + n)) ((p, A, 16 + n) :: LA)
    /\ AHEAPa (ac_L F) RNG' (psa_m s') (MI.LBa F ((p, A, 16 + n) :: LA) LBL) m'
    /\ LIB m' d (pws c) LA LBL
    /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' A (16 + n)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (16 + n + 7)).

  (** the post at deflateCopy's return (du's dcopy_post): [dg] the granted D-state the call starts from, [m] its memory, [cg]
      V's cell record, [z] the source's z_stream scalars (the copy is filed as ZO_def z dd), [hnv] the handle size, [pd] the
      copy's word; on success the copy is A_hputLS's pending stream *)
  Definition dcopy_postA (F : actxA) (dg : DS) (m : mem) (cg : vmc) (z : zstrm) (hnv pd : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : (option deflate_state * Z) * DS -> PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => let '(res, d1) := r in let '(od, rcv) := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
        ms' = MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz rcv) a1 a2 a3 a4 a5 a6 a7
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (MState.ret_pc x1) fc' None m' (PropExec.seg_rom psegs)
        /\ FP.frm0 fc' /\ -2^31 <= rcv < 2^31
        /\ dinv d1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 5 dg d1
        /\ presFA AI F (winVA F) m m'
        /\ match od with
           | Some dd => rcv = Z_OK
                        /\ exists nb : list (N * (aptrA * Z)),
                             MemInvAc (HL.librepPendA srep_defA srep_infA trepA tfpA (ZO_def z dd) pd hnv nb) hp AI glob_shzA
                               F RNG' d1 s' m' cg
           | None => rcv <> Z_OK /\ MemInvAc LIB hp AI glob_shzA F RNG' d1 s' m' cg
           end.

  (** THE SITE: deflateCopy(A + 16, pv) at sp = ac_sp F after arm 12's dsl_zalloc granted the 128-byte block at [A]
      (zinl_grantA with n = 112; entry memory [m0] / state [s0], granted memory [m] / state [s] / footprint [RNG]), the
      source stream in slot [slot] of [d] at word [pv] (du's statement, the AU forms above) *)
  Definition dcopy_call_site_r2_stmt : Prop :=
    forall (F : actxA) (d : DS) (s0 s : PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m0 m : mem)
           (c : vmc) (LA LBL : list ablk3) (errv : word) (p : aptrA) (A pv hnv : Z) (slot : N) (z : zstrm) (ds : deflate_state)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      zinl_grantA F d s0 c LA LBL m0 (ac_sp F) 112 errv s RNG m p A ->
      (* ed.3: the runtime facts MemInvAc's last conjunct needs (                   /       ), at the granted memory *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m ->
      ab3_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (DSt.d_cfg d) <= ac_pay F ->
      ac_pay F + zlength (DSt.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) ->
      dinv d -> DSt.d_pc d <= DSt.d_fe d -> DSt.d_alloc_n d + 5 < 2^31 ->
      (slot < 16)%N -> nthN slot (DSt.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      nthN slot (pws c) 0 = pv -> 0 < pv < 2^64 -> 0 <= hnv < 2^64 ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; DCOPY_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) DCOPY_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateCopy14_m hk ds)
                (ZA.zgrantA d p (16 + 112))) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ dcopy_postA F (ZA.zgrantA d p (16 + 112)) m (set_arena c A (mv_live c + (16 + 112))) z hnv (A + 16)
                          x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MState.MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (A + 16)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A_DEFLATECOPY) fc None m (PropExec.seg_rom psegs)).
End DcopyCallSiteA.
