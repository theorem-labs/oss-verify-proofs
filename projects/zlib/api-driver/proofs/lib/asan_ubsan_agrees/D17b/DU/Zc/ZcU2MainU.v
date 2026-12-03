(* zlib 1.4 (      ,           ): PORTED to the 1.4 image by                      from the 1.3.1 text (md5         ):
   the inner statement at uncompress2_z (uncompress2z_stmtU) over ZcU2TopU's Pro14 / Exit14 walks and the ported
   ZcU2LoopU, the post ZcStmtDU.zc_postu, then the two wrappers (uncompress2_proof, uncompress_proof). *)
(* mmap-port            (           uncompress2's machine loop and top are mmap-port's; unit-d keeps the model side) *)
(** * DU/Zc/ZcU2MainU: uncompress2_stmtU (ZC_U), from the inflate contract at the zc hook instance and uncompress2's two
    other library calls (ZcHkStmtIU: INFINIT_ZC, inflateEnd at HK_ZC).

    The model is ONE zliftD of uncompress2_hm. It runs at the empty block table and is carried back to the caller's table
    (ZcLift.zliftD_tbl, with unit-d's ZcU2TopModelU.u2_hm_frees), then splits at inflateInit2_m's return
    (ZcU2TopModelU.u2_init_split) and at inflateEnd_m's (u2_rest_split). The machine side is ZcU2TopU's walks around
    ZcU2LoopU's loop.
    Named hypotheses besides the three contracts: the loop's INF_STUCK, CAR_INFLATE and TOT_INFLATE; CAR_INIT2 (car_init2's
    text, pc-inflate's InflateCarrier); SREP_WR (isk_wr's wr_at line,                      the z_stream's 112 bytes are
    writable wherever srep_inf holds); UI_INFLATE and UI_INIT2 (INFL_CONSUMED, mmap-port           , ZcU2StepU: the
    state never primed, so each pass consumes 0 or more); U2_DT (C5 fix (B),           /                    , unit-d's
    ZcU2DtRunU): INFINIT_ZC's stream holds the entry's junk data_type (ZcU2DtU.dt_of), and the model's continuation
    from it runs as from the model's own stream. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI: the      re-point of U_RELRO_LO / U_RELRO_HI *)
(*                         speed only (OVER-120, 177 s u;     (6),            ): the mirror of          's ed.2b of the
   DP twin ZcU2MainP: in the two wrapper proofs the arithmetic side goals run LiaFastL.alia (= prune the non-arithmetic
   context, then lia; NOT step 3: lia itself is not redefined) instead of lia: the bodies of lw1 / lw2 / lw3, the lia
   alternatives of the INNER dispatch (now four sentences), the pro- / epilogues' ltac:(..) arguments, stack_not_client's
   side goal, rauxv's split; and the SC replace by lia over HSP first (full lia as fallback). One Require (LiaFastL
   ed.3, 24da0a05); statements unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* CAR: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiLawsHkU ZiStmtHkU ZiStmtHk0U ZiEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZcStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2LoopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2MainU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LoopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TopModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcHkStmtIU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtRunU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqApi.   (* zs_with_dt: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* The disjunctive premises are hidden (ZcC2MainU.hide): every lia of the proof would case-split on them. *)
Ltac hideH H := let T := type of H in change (ZcC2MainU.hide T) in H.
Ltac unhide H X := pose proof H as X; unfold ZcC2MainU.hide in X.
(** ZcU2StepU states its facts with ZIface.zlength, this file with Prelim.zlength: the same function *)
Ltac zl := unfold Prelim.zlength, ZIface.zlength in *.
(** step the machine before the model's first action *)
Ltac to_evt := match goal with |- implM _ ?C ?s ?Q _ => refine (implM_evt psegs C s Q (fun ms => implM psegs C s Q ms) _ _ (fun ms' H => H)) end.

(** car_init2 (InflateCarrier, pc-inflate) at ivar_16: inflateInit2_'s fresh state keeps the carrier. A named hypothesis
    until the carrier window lays it *)
Definition CAR_INIT2 : Prop :=
  forall (St : Type) (hooks : zhooks St) (zc : ZCall) (wb : Z) (st : St) (s : inflate_state) (r : ZRet) (st' : St),
    Inflate.inflateInit2_m ivar_16 hooks zc wb st = Prog.MRet ((Some s, r), st') -> InflateCarDef.CAR s.

(** isk_wr's wr_at line (                    /       , pc-inflate's isk_wr window): a represented z_stream's 112 bytes are
    writable. A named hypothesis until isk_wr lays *)
Definition SREP_WR : Prop :=
  forall (hk : ZRepU.hook_kind) (m : mem) L HA pv z s, ZiRepU.srep_inf_h hk m L HA pv z s -> wr_at psegs m pv 112.

(** ** Model-side helpers *)
(** inflateInit2_'s stream starts at total_out 0 *)
Lemma u2_init_tot : forall t sc cf s r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG t sc cf []) = Prog.MRet ((Some s, r), g1) ->
  zs_total_out (zr_strm r) = 0.
Proof.
  intros t sc cf s r g1 E.
  change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []) in E. rewrite ZLogUncompress.inflateInit2_gh in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|]; [| discriminate E].
  destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  injection E as -> <- <-. cbn [zret0 zr_strm].
  assert (T : zs_total_out (snd (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))))) = 0)
    by reflexivity.
  rewrite EI in T. exact T.
Qed.

(** ... and its data_type is 0 (C5 fix (B): U2_DT's zrng premise on the model's stream) *)
Lemma u2_init_dt : forall t sc cf s r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG t sc cf []) = Prog.MRet ((Some s, r), g1) ->
  zs_data_type (zr_strm r) = 0.
Proof.
  intros t sc cf s r g1 E.
  change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []) in E. rewrite ZLogUncompress.inflateInit2_gh in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|]; [| discriminate E].
  destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  injection E as -> <- <-. cbn [zret0 zr_strm].
  assert (T : zs_data_type (snd (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))))) = 0)
    by reflexivity.
  rewrite EI in T. exact T.
Qed.

(** inflateEnd frees the state's blocks *)
Lemma ie_frees_perm : forall s, Permutation (ZiEndWalkU.ie_frees s) (inf_blks s).
Proof.
  intros s. unfold ZiEndWalkU.ie_frees, inf_blks, oblk.
  destruct (is_window_blk s); [apply perm_swap| apply Permutation_refl].
Qed.

(** a D-state that agrees with [d] outside its blocks and counter, with blocks emptied and carried back *)
Lemma sd_back : forall (d d2 : DS), sd_alloc_n (sd_blocks d2 (d_blocks d)) (d_alloc_n d) = d ->
  sd_blocks (sd_alloc_n (sd_blocks d2 []) (d_alloc_n d2)) ([] ++ d_blocks d) = sd_alloc_n d (d_alloc_n d2).
Proof. intros d d2 E. rewrite <- E. destruct d2; reflexivity. Qed.

Section Lift.
  Context {rc : runConstT}.

  (** the cursor cells and the total_out cell of a represented inflate stream *)
  Lemma cur_inf : forall hk (m : mem) L HA pv z s, ZiRepU.srep_inf_h hk m L HA pv z s ->
    exists ni ai no ao : word, ZdLawsU.zs_cur m pv ni ai no ao.
  Proof.
    intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
    exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
  Qed.

  Lemma tot_inf : forall hk (m : mem) L HA pv z s, ZiRepU.srep_inf_h hk m L HA pv z s ->
    rw_cells psegs m (pv + AddrU.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))].
  Proof. intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _). destruct ZS as (_ & _ & _ & _ & _ & TOT & _). exact TOT. Qed.

  (** a byte window split in two *)
  Lemma cb_split : forall (m : mem) A (n k : nat) bs, rw_cells psegs m A [CB (k + n) bs] ->
    rw_cells psegs m A [CB k (firstn k bs)] /\ rw_cells psegs m (A + Z.of_nat k) [CB n (skipn k bs)].
  Proof.
    intros m A n k bs H. pose proof H as [[[WF _] _] _]. cbn [cell_wf] in WF.
    assert (H2 : rw_cells psegs m A ([CB k (firstn k bs)] ++ [CB n (skipn k bs)])).
    { eapply rw_cells_recast; [exact H| | |].
      - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn. split; [lia|]. split; [lia| exact I].
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r, firstn_skipn. reflexivity.
      - cbn [cells_size csize app]. lia. }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m A _ _)) in H2. cbn [cells_size csize] in H2.
    rewrite Nat.add_0_r in H2. exact H2.
  Qed.

  (** a window [A, B) above the caller's sp keeps stk across a call that keeps its bytes *)
  Lemma stk_rpres : forall LB SP' (X : Z -> Prop) (m m' : mem) A B, rpres LB SP' X m m' -> stk psegs m A B -> SP' <= A ->
    (forall a, A <= a < B -> ~ X a) -> stk psegs m' A B.
  Proof.
    intros LB SP' X m m' A B PR (H0 & H1 & H) HA NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
    destruct (H a Ha) as [W (b & R)].
    destruct (PR a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E WW].
    split; [exact (WW W)|]. exists b. unfold mrd in *. rewrite E. exact R.
  Qed.
End Lift.

Section Main.
  Context {rc : runConstT}.
  (*                     (       C3): DINF is the hp = 0 instance; uncompress2's stream never gets a gz_header *)
  Hypothesis DINF : ZiStmtHk0U.inflate_stmtU_h0 ZiStmtHkU.HI_ZC.
  Hypothesis STUCK : ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : ZcU2StepU.CAR_INFLATE.
  Hypothesis UIINF : ZcU2StepU.UI_INFLATE.   (* INFL_CONSUMED *)
  Hypothesis TOTI : ZcU2LoopU.TOT_INFLATE.
  Hypothesis U2DT : ZcU2DtRunU.U2_DT.   (* C5 fix (B): the model ignores the init stream's data_type *)
  Hypothesis CARINIT : CAR_INIT2.
  Hypothesis UIINIT : ZcU2StepU.UI_INIT2.   (* INFL_CONSUMED *)
  Hypothesis SRWR : SREP_WR.
  Hypothesis INFINIT : ZcHkStmtIU.inflateInit__zcU.
  Hypothesis INFEND : ZcHkStmtIU.inflateEnd_hkU ZRepU.HK_ZC req_zc.

  (* zlib 1.4 (      ,           ; model move M3). The body uncompress2 had at 1.3.1 is uncompress2_z's now
     (AddrU.f_uncompress2_z); uncompress2 (a 48-byte frame) and uncompress (32 bytes) are wrappers that copy the length
     cell(s) into their own frame words, call uncompress2_z on them and copy back (DU/Zc/ZcU2TopU, Section Wrap14).
     The walk below proves the INNER statement [uncompress2z_stmtU]: ZcStmtDU.uncompress2_stmtU with the entry
     f_uncompress2_z and 48 bytes less stack (the larger wrapper's frame); [uncompress2_proof] and [uncompress_proof]
     follow from it by the wrapper walks. The post is ZcStmtDU.zc_postu (1.4's *destLen). *)
  Definition uncompress2z_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + (ZcStmtDU.ZC_STACK_U - 48) <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZcStmtDU.ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegs m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegs m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegs m slc [C8 (Z_to_bv 64 (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 -> rclient_range LB (bv_unsigned sp) slc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src \/ src + zlength inb <= slc) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      ArmStmtP.prelro_cells0 m ->
      (dst + dlen <= AddrU.img_lo \/ AddrU.img_hi <= dst) -> bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= dlc) -> (slc + 8 <= AddrU.img_lo \/ AddrU.img_hi <= slc) ->
      (src + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> slc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          ZcStmtDU.zc_postu d st LB m lo ab dst dlen dlc slc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrU.f_uncompress2_z) fc None m (seg_rom psegs)).

  Theorem uncompress2z_proof : uncompress2z_stmtU.
  Proof.
    unfold uncompress2z_stmtU.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src slc dlen inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 SLC SLC8 SLC0 RSRC RDST RDLC RSLC AP1 AP2 AP3 AP4 AP5 AP6
           UR DSTIMG PAD DLCIMG SLCIMG SRCIMG DSTAB DLCAB SLCAB SRCAB.
    hideH AP1. hideH AP2. hideH AP3. hideH AP4. hideH AP5. hideH AP6. hideH DSTIMG. hideH DLCIMG. hideH SLCIMG. hideH SRCIMG.
    unfold ZcStmtDU.ZC_STACK_U, ZcStmtDU.ZC_TICKS in *.
    pose proof (@ATOP_lo rc) as AL.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia))
      as (SSIDE & SRC4).
    replace (src - 4 + (zlength inb + 4)) with (src + zlength inb) in SSIDE by ring.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (DSIDE & _).
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DLSIDE & DLC0).
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo slc 8 HP RSLC ltac:(lia) ATL ltac:(lia)) as (SLSIDE & _).
    hideH SSIDE. hideH DSIDE. hideH DLSIDE. hideH SLSIDE.
    (* ---- the whole run, at the empty table ---- *)
    destruct (ZcU2TopModelU.u2_hm_frees dlen inb (zlength inb) (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (aR & gR & E & HF).
    apply (ZcLift.zliftD_tbl psegs raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb))
             d aR gR st _ _ E HF).
    match goal with |- implM _ _ _ ?Q _ => set (QT := Q) end.
    (* ---- the prologue, to inflateInit_'s entry ---- *)
    to_evt.
    unhide DLSIDE DLS. unhide SLSIDE SLS. unhide AP6 A6.
    (*     (        ): u2_pro's eight arithmetic premises, one sentence each (ZcU2TopU.u2_pro l.133-139) *)
    assert (UP1 : lo + 32720 <= bv_unsigned sp) by LiaFastL.alia.
    assert (UP2 : bv_unsigned sp <= 2^47) by LiaFastL.alia.
    assert (UP3 : dlc + 8 <= 2^47) by LiaFastL.alia.
    assert (UP4 : 0 <= dlen < 2^64) by LiaFastL.alia.
    assert (UP5 : slc + 8 <= 2^47) by LiaFastL.alia.
    assert (UP6 : 0 <= zlength inb < 2^63) by LiaFastL.alia.
    assert (UP7 : 0 < dst < 2^63) by LiaFastL.alia.
    assert (UP8 : 0 < src < 2^63) by LiaFastL.alia.
    apply (ZcU2TopU.u2_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo dst dlc src slc dlen (zlength inb) MI ST UP1 SP16 UP2 DLC DLC0 DLC8 UP3 DLS UP4
             SLC SLC0 SLC8 UP5 SLS ltac:(clear - A6; lia) UP6 UP7 UP8).
    clear DLS SLS A6 UP1 UP2 UP3 UP4 UP5 UP6 UP7 UP8.
    intros m1 j1 j2 a3v MI1 ST1 FR1 DLC1 SLC1 MU1 WM1. apply evt_done.
    set (SP := bv_unsigned sp + -160) in *.
    assert (HSP : SP + 160 = bv_unsigned sp) by (unfold SP; ring).
    clearbody SP.
    assert (SPM : SP mod 16 = 0) by (clear - HSP SP16; Z.div_mod_to_equations; lia).
    assert (SPB : AddrU.img_hi < ATOP /\ ATOP <= lo /\ lo + 32560 <= SP /\ SP + 160 = bv_unsigned sp /\ bv_unsigned sp <= ab
                  /\ ab <= 2^47) by (clear - AL ATL LOSP HSP SPAB AB; lia).
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
    (* the prologue wrote its frame only (the 1.3.1 code also zeroed *destLen): the old two-range footprint, weakened *)
    assert (MU1' : munch [(SP, bv_unsigned sp); (dlc, dlc + 8)] m m1)
      by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; clear; intros; lia).
    clear MU1. rename MU1' into MU1.
    (* the frame: the stream (112 bytes at SP), the six saves *)
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 (SP) [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0); CB 52 j1;
                    C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2] _)) in FR1.
    destruct FR1 as [ZS1 SAV1]. cbn [cells_size csize] in SAV1.
    replace (SP + Z.of_nat (8 + (4 + (52 + (8 + (8 + (8 + (24 + 0)))))))) with (SP + 112) in SAV1 by lia.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 (SP) [C8 (Z_to_bv 64 src); C4 (Z_to_bv 64 0)]
                  [CB 52 j1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 j2]) ZS1) as [CI1 _].
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 (SP) [C8 (Z_to_bv 64 src)] [C4 (Z_to_bv 64 0)])) in CI1.
    destruct CI1 as [NI1 AI1]. cbn [cells_size csize] in AI1. replace (SP + Z.of_nat (8 + 0)) with (SP + 8) in AI1 by lia.
    (* ---- the facts inflateInit_ takes, at m1 ---- *)
    assert (W1OUT : ZcC2LoopU.wout [(SP, bv_unsigned sp); (dlc, dlc + 8)]).
    { unfold ZcC2LoopU.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [right; clear - SPB; lia| exact DLCIMG]. }
    assert (HP1 : RHEAP st (LB ++ []) m1).
    { rewrite app_nil_r. eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|].
      constructor; [| constructor; [| constructor]].
      - left. cbn [fst]. clear - SPB; lia.
      - exact (@ZcC2MainU.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(clear - SPB; lia)). }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 (sd_blocks d [])).
    { apply (ZcC2MainU.aef_cells_eqd m1 d); [exact (ZcC2LoopU.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT)| apply ZcC2MainU.sdb_sched
      | apply ZcC2MainU.sdb_alloc| apply ZcC2MainU.sdb_cfg]. }
    assert (UR1 : ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopU.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL. unhide DLCIMG DI.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; (split; [lia|]); [right; clear - SPB; lia| clear - DI; lia]. }
    (* ---- the caller's facts at m1 ---- *)
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { unhide DSIDE DS'. unhide AP2 A2.
      eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopU.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; [clear - DS' SPB; lia| clear - A2; lia]. }
    assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map. unhide SSIDE SS. unhide AP3 A3.
      apply ZcC2LoopU.Forall_disjoint. unfold zlength in SS, A3.
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SS A3 SPB; lia. }
    assert (PAD1 : bytes_at psegs m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      unhide SSIDE SS. unhide AP3 A3.
      apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SS A3 SPB LI; lia. }
    assert (R01 : rpres LB (bv_unsigned sp) (ZcStmtDU.zcX dst dlen dlc slc) m m1).
    { apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| split; [| exact I]].
      - intros Hin. exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Hin SPB; lia) HC).
      - intros Hin. apply NX. unfold ZcStmtDU.zcX. right; left. exact Hin. }
    (* ---- inflateInit_ (INFINIT_ZC), then the split at its return ---- *)
    pose proof (INFINIT (sd_blocks d []) st LB [] ZcU2LoopU.HA0 m1 (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) (Z_to_bv 64 SP)
                  gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a3v a4 a5 a6 a7 (Z_to_bv 64 dst) (Z_to_bv 64 (zlength inb))
                  (Z_to_bv 64 dlen) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab (SP) errv (Z_to_bv 64 src) j1 j2) as H1.
    rewrite !unsigned_lit in H1 by lia.
    rewrite ZcLift.d_blocks_sdb, ZcC2MainU.sdb_sched, ZcC2MainU.sdb_alloc, ZcC2MainU.sdb_cfg in H1.
    assert (PLC : (exists b, In b (LB ++ []) /\ blk_addr b <= SP /\ SP + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b + blk_size b)
                  \/ (SP <= SP /\ SP + ZiStmtDU.ZSTRM_SIZE' <= ab)) by (right; unfold ZiStmtDU.ZSTRM_SIZE'; clear - SPB; lia).
    specialize (H1 HP1 I AEF1 ERR1 AUX1 MI1 UR1 ST1 ATL ltac:(unfold ZiStmtDU.ZI_STACK_U; clear - SPB; lia) ltac:(clear - SPB; lia) AB
                   SPM TP eq_refl FRM DS32 DAN ltac:(unfold ZiStmtDU.ZI_TICKS; clear - DAT; lia) DCF (ids_ok_nil _) ZS1
                   ltac:(clear - SPM; Z.div_mod_to_equations; lia) ltac:(clear - SPB; lia) PLC
                   ltac:(unfold ZiStmtDU.ZSTRM_SIZE'; clear - SPB; lia)).
    clear PLC.
    match type of H1 with implM _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    change (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR') with (Z_to_bv 64 AddrU.d_lit_zlib_version) in H1.
    change (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') with (Z_to_bv 64 112) in H1.
    change (Z_to_bv 64 ZiStmt2DU.U_INFLATEINIT_) with (Z_to_bv 64 AddrU.f_inflateInit_) in H1.
    apply (ZcU2TopModelU.u2_init_split psegs raw_malloc raw_free dlen inb (zlength inb) (sd_blocks d []) st Q1 QT _ H1).
    intros a1 g1 d1 stS ms1 E1 POST1 Et Es Ec.
    rewrite ZcC2MainU.sdb_alloc, ZcC2MainU.sdb_sched, ZcC2MainU.sdb_cfg in E1.
    rewrite ZcC2MainU.sdb_sched in Es. rewrite ZcC2MainU.sdb_cfg in Ec.
    (* the bytes the call may write: none of the caller's, the frame's 8 junk bytes, or the saves *)
    assert (NZI : forall A n, (bv_unsigned sp <= A \/ A + n <= lo \/ A + n <= SP + 12 \/ SP + 112 <= A) ->
                    (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A) ->
                    forall a, A <= a < A + n -> ~ ZcHkStmtIU.ziicX (SP) a).
    { intros A n H Him a Ha. unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE', ZcHookU.zc_X, PAEF_BLOCK.
      clear - H Him Ha SPB. intros [X|X]; lia. }
    assert (SAV2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIU.ziicX (SP)) m1 m2 ->
                      rw_cells psegs m2 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact SAV1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; right; lia| right; clear - SPB; lia]. }
    assert (R12G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIU.ziicX (SP)) m1 m2 ->
                     rpres LB (bv_unsigned sp) (ZcStmtDU.zcX dst dlen dlc slc) m1 m2).
    { intros m2 PR2. eapply ZcC2MainU.rpres_restrict.
      - eapply rpres_weaken; [exact PR2| clear - SPB; lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa].
      - intros a Ha HC Xa. unfold ZcHkStmtIU.ziicX in Xa. destruct Xa as [Xa|Xa].
        + exfalso. unfold ZiStmtDU.ZSTRM_SIZE' in Xa.
          exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Xa SPB; lia) HC).
        + unfold ZcStmtDU.zcX. right; right; right. unfold ZcHookU.zc_X in Xa. exact Xa. }
    unhide DSIDE DS'. unhide DSTIMG DI'. unhide DLSIDE DLS. unhide DLCIMG DLI. unhide SLSIDE SLS. unhide SLCIMG SLI.
    unhide SSIDE SS. unhide SRCIMG SI.
    assert (DST2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIU.ziicX (SP)) m1 m2 ->
                      rw_cells psegs m2 dst [CB (Z.to_nat dlen) junk]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact DST1| |]; cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia.
      - apply (ZcC2MainU.rcr_weaken _ _ _ _ _ _ RDST). clear - SPB; lia.
      - apply NZI; [clear - DS'; lia| exact DI']. }
    assert (DLC2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIU.ziicX (SP)) m1 m2 ->
                      rw_cells psegs m2 dlc [C8 (Z_to_bv 64 dlen)]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact DLC1| |]; cbn [cells_size csize].
      - apply (ZcC2MainU.rcr_weaken _ _ _ _ _ _ RDLC). clear - SPB; lia.
      - apply NZI; [clear - DLS; lia| exact DLI]. }
    assert (SLC2G : forall m2 : mem, rpres (LB ++ []) SP (ZcHkStmtIU.ziicX (SP)) m1 m2 ->
                      rw_cells psegs m2 slc [C8 (Z_to_bv 64 (zlength inb))]).
    { intros m2 PR2. eapply rpres_rw_cells; [exact PR2| exact SLC1| |]; cbn [cells_size csize].
      - apply (ZcC2MainU.rcr_weaken _ _ _ _ _ _ RSLC). clear - SPB; lia.
      - apply NZI; [clear - SLS; lia| exact SLI]. }
    destruct a1 as [[s|] r].
    2: { (* ---- inflateInit_ refused: the early return ---- *)
      unfold Q1 in POST1. cbv beta iota in POST1.
      destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv'
                         & nb & NL & -> & FRM' & ED1 & TK1 & _ & _ & _ & HP2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2 & RCR2
                         & RC1 & -> & ->).
      unfold ZcU2TopModelU.u2_hm2. cbv beta iota.
      apply ZcC2MainU.zliftD_ret. ret_pc_lits.
      pose proof (SAV2G m2 PR2) as SAV2.
      apply (ZcU2TopU.u2_fail _ m2 FR' fc' _ gp tp t0' t1' t2' _ _ a1' a2' a3' a4' a5' a6' a7' _ _ _ s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ra s0 s1 s2 s3 s4 SP (zr_rc r) SAV2 ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) RCR2
               ltac:(unfold Z_OK in RC1; exact RC1)).
      apply evt_done. unfold QT. cbv beta iota. unfold ZcStmtDU.zc_postu. cbn [fst snd].
      rewrite HSP, Z_to_bv_bv_unsigned.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m2, errv', junk.
      split; [reflexivity|]. split; [exact FRM'|].
      split; [rewrite !app_nil_r in HP2; exact HP2|]. split; [exact SO2|].
      split; [rewrite ED1; destruct d; reflexivity|].
      split; [rewrite ZcC2MainU.sdb_alloc; unfold ZiStmtDU.ZI_TICKS, ZcStmtDU.ZC_TICKS in *; clear - TK1; lia|].
      split; [apply (ZcC2MainU.aef_cells_eqd m2 d1); [exact AEF2| apply ZcC2MainU.sdb_sched| apply ZcC2MainU.sdb_alloc
             | apply ZcC2MainU.sdb_cfg]|].
      split; [exact MI2|].
      split.
      { pose proof (ZcC2MainU.stk_of_wr_at_above m2 _ _ WR2 ltac:(clear - SPB; lia) ltac:(unfold ZiStmtDU.ZSTRM_SIZE'; lia)) as SB.
        pose proof (stk_of_rw_cells psegs m2 _ _ SAV2) as SC. cbn [cells_size csize] in SC.
        unfold ZiStmtDU.ZSTRM_SIZE' in SB.
        replace (SP + 112) with (SP + 112) in SB by lia.
        replace (SP + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SC
          by (first [solve [clear - HSP; lia] | lia]).
        exact (stk_merge psegs m2 lo SP (bv_unsigned sp) ST2
                 (stk_merge psegs m2 SP (SP + 112) (bv_unsigned sp) SB SC ltac:(lia)) ltac:(lia)). }
      split; [exact ERR2|]. split; [exact AUX2|].
      split; [replace (zlength (@nil Z)) with 0 by reflexivity; clear - DL; lia|]. split; [constructor|].
      split.
      { pose proof (DST2G m2 PR2) as DST2.
        replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.sub_0_r.
        eapply rw_cells_recast; [exact DST2| | |].
        - destruct DST2 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
        - cbn. reflexivity.
        - cbn. reflexivity. }
      split; [exact (DLC2G m2 PR2)|].
      split; [intros _; exact (SLC2G m2 PR2)|].
      split; [eapply rpres_trans; [exact R01| exact (R12G m2 PR2)]|].
      split; [exact RCR2|]. split; [intros C; exfalso; exact (RC1 C)|]. split; [clear - DL; lia|]. clear - LI INL; lia. }
    (* ---- inflateInit_ succeeded: the stream at m2 ---- *)
    unfold Q1 in POST1. cbv beta iota in POST1.
    destruct POST1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv'
                       & nb & NL & -> & FRM' & ED1 & TK1 & IDN & NDN & LBR1 & HP2 & SO2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & PR2 & WR2
                       & RCR2 & RC0 & PERM & SREP & HD0).
    rewrite !app_nil_r in HP2, SREP, ED1. repeat rewrite app_nil_r in SREP.
    destruct (ZcU2TopModelU.u2_init_run _ _ _ _ _ _ E1) as (JS & WIN & TK & _).
    pose proof (CARINIT _ _ _ _ _ _ _ _ E1) as CR0. pose proof (UIINIT _ _ _ _ _ _ _ _ E1) as UI0.
    pose proof (u2_init_tot _ _ _ _ _ _ E1) as TOT0.
    assert (DB1 : d_blocks d1 = nb) by (rewrite ED1, ZcC2MainU.sda_blocks, ZcLift.d_blocks_sdb; reflexivity).
    assert (TK1' : d_alloc_n d1 = d_alloc_n d + 1).
    { rewrite Et, TK. apply ZcU2StepU.ticks1; clear - DAN DAT; lia. }
    unfold ZcU2TopModelU.u2_hm2. cbv beta iota.
    (* ---- next_out = dest, avail_out = 0, the cap (+0x88 .. +0xe0) ---- *)
    rewrite RC0. change (Z_to_bv 64 Z_OK) with (Z_to_bv 64 0). ret_pc_lits.
    to_evt.
    destruct (cur_inf _ _ _ _ _ _ _ SREP) as (ni & ai & no & ao & (CNI2 & CAI2 & CNO2 & CAO2)).
    replace (SP + AddrU.o_z_stream__next_out) with (SP + 24) in CNO2 by lia.
    replace (SP + AddrU.o_z_stream__avail_out) with (SP + 32) in CAO2 by lia.
    apply (ZcU2TopU.u2_ok0 _ m2 FR' fc' _ gp tp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' no ao
             SP dlc slc dst (zlength inb) dlen MI2 CNO2 CAO2 ltac:(clear - DST0 DSTAB AB DL; lia) ltac:(clear - DL; lia)).
    intros m3 a0'' a1'' MI3 MU3 WM3 CNO3 CAO3. apply evt_done.
    (* ---- the loop's entry facts at m3 ---- *)
    assert (W3OUT : ZcC2LoopU.wout [(SP + 24, SP + 36)]).
    { unfold ZcC2LoopU.wout. constructor; [cbn [fst snd]; right; clear - SPB; lia| constructor]. }
    assert (W3D : forall A n, (bv_unsigned sp <= A \/ A + n <= SP + 24 \/ SP + 36 <= A) -> disjoint_from [(SP + 24, SP + 36)] A n).
    { intros A n HA0. apply ZcC2LoopU.Forall_disjoint. constructor; [cbn [fst snd]; clear - HA0 SPB; lia| constructor]. }
    assert (NIC3 : rw_cells psegs m3 (SP) [C8 (Z_to_bv 64 src)]).
    { eapply rw_cells_transport; [| exact MU3| exact WM3| apply W3D; cbn [cells_size csize]; clear; lia].
      eapply rpres_rw_cells; [exact PR2| exact NI1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; left; clear; lia| right; clear - SPB; lia]. }
    assert (AIC3 : rw_cells psegs m3 (SP + 8) [C4 (Z_to_bv 64 0)]).
    { eapply rw_cells_transport; [| exact MU3| exact WM3| apply W3D; cbn [cells_size csize]; clear; lia].
      eapply rpres_rw_cells; [exact PR2| exact AI1| left; clear - SPB; lia|]. cbn [cells_size csize].
      apply NZI; [right; right; left; clear; lia| right; clear - SPB; lia]. }
    assert (CUR3 : zi_cursors m3 (SP) src 0 dst 0).
    { unfold zi_cursors. replace (SP + AddrU.o_z_stream__next_in) with (SP) by lia.
      replace (SP + AddrU.o_z_stream__avail_in) with (SP + 8) by lia.
      replace (SP + AddrU.o_z_stream__next_out) with (SP + 24) by lia.
      replace (SP + AddrU.o_z_stream__avail_out) with (SP + 32) by lia.
      exact (conj NIC3 (conj AIC3 (conj CNO3 CAO3))). }
    set (z1 := zr_strm r) in *.
    assert (SR3 : ZiRepU.srep_inf_h ZRepU.HK_ZC m3 (bmap (d_blocks d1) NL) ZcU2LoopU.HA0 (SP) z1 s).
    { rewrite DB1. apply (ZiLawsHkU.curi_hk ZRepU.HK_ZC m2 m3 _ _ _ _ _ ltac:(cbv; discriminate) SREP).
      - intros a Ha. apply MU3.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 24 <= a < SP + 36)).
        { destruct Ha as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold fp_strm in HS. unfold ZdLawsU.cur_ivl in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - pose proof (bmap_In _ _ _ _ Hb) as IX. assert (IX' : In blk (LB ++ NL)) by (apply in_or_app; right; exact IX).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP2 IX') as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB AL. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 src), (Z_to_bv 64 0), (Z_to_bv 64 dst), (Z_to_bv 64 0). exact CUR3. }
    assert (SAV3 : rw_cells psegs m3 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_transport; [exact (SAV2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize]. clear; lia. }
    assert (DLC3 : rw_cells psegs m3 dlc [C8 (Z_to_bv 64 dlen)]).
    { eapply rw_cells_transport; [exact (DLC2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize].
      clear - DLS SPB; lia. }
    assert (SLC3 : rw_cells psegs m3 slc [C8 (Z_to_bv 64 (zlength inb))]).
    { eapply rw_cells_transport; [exact (SLC2G m2 PR2)| exact MU3| exact WM3|]. apply W3D. cbn [cells_size csize].
      clear - SLS SPB; lia. }
    assert (INB3 : bytes_at psegs m3 src (to_bytes inb)).
    { eapply bytes_at_transport; [| exact MU3|].
      - eapply rpres_bytes_at; [exact PR2| exact INB1| |]; unfold to_bytes; rewrite length_map.
        + pose proof (ZcC2LoopU.rclient_range_sub _ _ _ _ 4 (zlength inb) RSRC ltac:(clear; lia) LI ltac:(clear; lia)) as R.
          replace (src - 4 + 4) with src in R by ring. unfold zlength in R. apply (ZcC2MainU.rcr_weaken _ _ _ _ _ _ R).
          clear - SPB; lia.
        + apply NZI; [unfold zlength in SS; clear - SS SPB; lia| unfold zlength in SI; clear - SI; lia].
      - apply W3D. unfold to_bytes. rewrite length_map. unfold zlength in SS. clear - SS SPB; lia. }
    assert (PAD3 : bytes_at psegs m3 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [| exact MU3|].
      - eapply rpres_bytes_at; [exact PR2| exact PAD1| |]; cbn [to_bytes map length]; change (Z.of_nat 4) with 4.
        + pose proof (ZcC2LoopU.rclient_range_sub _ _ _ _ 0 4 RSRC ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - LI; lia)) as R.
          rewrite Z.add_0_r in R. apply (ZcC2MainU.rcr_weaken _ _ _ _ _ _ R). clear - SPB; lia.
        + apply NZI; [clear - SS SPB LI; lia| clear - SI LI; lia].
      - apply W3D. cbn [to_bytes map length]. change (Z.of_nat 4) with 4. clear - SS SPB LI; lia. }
    assert (UR2 : ArmStmtP.prelro_cells0 m2).
    { apply (ZcC2MainU.urelro_rpres _ _ _ m1 m2 UR1 PR2). intros a Ha. unfold D17b.DU.RDriver_iface.PRELRO_LO, D17b.DU.RDriver_iface.PRELRO_HI in Ha.
      unfold ZcHkStmtIU.ziicX, ZiStmtDU.ZSTRM_SIZE', ZcHookU.zc_X, PAEF_BLOCK. clear - Ha SPB. intros [X|X]; lia. }
    assert (UR3 : ArmStmtP.prelro_cells0 m3) by exact (ZcC2LoopU.urelro_frame_out m2 m3 _ UR2 MU3 W3OUT).
    assert (HP3 : RHEAP stS (LB ++ NL) m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|].
      constructor; [left; cbn [fst]; clear - SPB; lia| constructor]. }
    assert (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1) by exact (ZcC2LoopU.aef_cells_frame_out m2 m3 _ d1 AEF2 MU3 WM3 W3OUT).
    assert (ERR3 : rw_cells psegs m3 RERRNO [C4 errv']).
    { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX3 : rauxv_ok m3 ab).
    { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
      apply Forall_cons; [cbn [fst snd]; split; [clear - SPB; lia| right; clear - SPB; lia]| apply Forall_nil]. }
    assert (ST3 : stk psegs m3 lo SP) by exact (U2Kit.stk_wmono m2 m3 lo SP ST2 ltac:(clear - SPB; lia) WM3).
    assert (R23 : rpres LB (bv_unsigned sp) (ZcStmtDU.zcX dst dlen dlc slc) m2 m3).
    { apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside].
      split; [| exact I]. intros Hin. exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Hin SPB; lia) HC). }
    assert (OUT3 : exists jo, rw_cells psegs m3 dst [CB (Z.to_nat dlen) jo]).
    { exists junk. eapply rw_cells_transport; [exact (DST2G m2 PR2)| exact MU3| exact WM3|]. apply W3D.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. clear - DS' SPB; lia. }
    destruct OUT3 as (jo & OUT3).
    assert (DSP : rw_cells psegs m3 dst ([CB 0 []] ++ [CB (Z.to_nat dlen) jo])).
    { eapply rw_cells_recast; [exact OUT3| | |].
      - destruct OUT3 as [[W _] _]. split; [cbn; reflexivity|]. exact W.
      - cbn. reflexivity.
      - cbn. reflexivity. }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m3 dst _ _)) in DSP. destruct DSP as [DS0 DS1].
    cbn [cells_size csize] in DS1. change (dst + Z.of_nat (0 + 0)) with (dst + 0) in DS1. rewrite Z.add_0_r in DS1.
    (* ---- the loop ---- *)
    assert (HOUT : ZcC2MainU.hide (dst = dst /\ dlen = dlen)) by (unfold ZcC2MainU.hide; split; reflexivity).
    assert (T0R : 0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2^31) by (clear - DAN DAT; lia).
    pose proof (ZcU2StepU.u2_init inb dlen (d_alloc_n d) (is_self_blk s) DL T0R s z1 JS CR0 UI0 WIN) as X0.
    cbv zeta in X0. destruct X0 as (BK0 & PRM0 & MD0 & TK0 & M0).
    refine (ZcU2LoopU.u2_loop DINF STUCK CARI UIINF TOTI _ (ZcU2TopModelU.REST_hm dlen (zlength inb))
              (ZcU2TopModelU.RU_hm dlen (zlength inb))
              inb src dst dlen dlc slc dst dlen LB lo SP (bv_unsigned sp) ab m (d_alloc_n d) (d_sched32 d) (d_cfg d) st (is_self_blk s)
              gp tp s4 s3 s2 s1 s0 ra d
              HSP ATL LOSP SPM SPAB AB TP T0R DS32 DCF INBB INL RSRC SSIDE SRCIMG HOUT DL DST0 RDST DSIDE DSTIMG DSTAB SRCAB
              AP1
              RDLC RSLC DLSIDE SLSIDE DLCIMG SLCIMG AP2 AP4
              (Z.to_nat (dlen + zlength inb + 4)) QT (dlen + zlength inb + 4) (mkU2 s z1 (zlength inb) dlen 0 0 0 [] Z_OK)
              d1 stS NL errv' m3 FR' fc' (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x8c))) t0' t1' t2' a0'' a1'' a2' a3' a4'
              a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' _ _ BK0 PRM0 MD0 _ _ FRM' _).
    - rewrite M0. clear - DL LI. zl. lia.
    - rewrite Z2Nat.id by (clear - DL LI; lia). lia.
    - rewrite TK1'. exact TK0.
    - unfold ZcU2LoopU.u2_mem. cbn [u2_s u2_z u2_in_pos u2_avail_in u2_avail_out].
      replace (ZcU2StepU.u2_out (mkU2 s z1 (zlength inb) dlen 0 0 0 [] Z_OK)) with (@nil Z) by reflexivity.
      replace (zlength (@nil Z)) with 0 by reflexivity. rewrite !Z.add_0_r, Z.sub_0_r.
      refine (conj SR3 (conj CUR3 (conj DS0 (conj (ex_intro _ jo DS1) (conj MI3 (conj ST3 (conj UR3 (conj INB3 (conj PAD3
                (conj SAV3 (conj DLC3 (conj SLC3 (conj HP3 _))))))))))))).
      split; [rewrite DB1; exact LBR1|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|].
      split; [rewrite DB1, TK1'; rewrite <- (app_nil_r nb);
              exact (ZcU2LoopU.ids_ok_grant nb [] (d_alloc_n d) (d_alloc_n d + 1) (ids_ok_nil _) ltac:(lia)
                       ltac:(rewrite <- TK1'; exact IDN) NDN)|].
      split; [rewrite Es; reflexivity|]. split; [rewrite Ec; reflexivity|].
      split; [rewrite ED1; destruct d; reflexivity|]. split; [exact SO2|].
      split; [exact TOT0|]. split; [rewrite DB1; exact PERM|].
      eapply rpres_trans; [exact R01|]. eapply rpres_trans; [exact (R12G m2 PR2)| exact R23].
    - (* ---- the loop's exit (+0x12c): *sourceLen, *destLen, inflateEnd (HK_ZC), the rc, the epilogue ---- *)
      unfold ZcU2LoopU.u2_X.
      intros y d2 st2 LBL2 errv2 m4 F4 fc4 ra4 q04 t14 t24 a14 a24 a34 a44 a54 a64 a74 t34 t44 t54 t64
             BKY MDLY TKY ERRY ERNG MMY FRMY.
      hideH DS'. hideH DI'. hideH DLS. hideH DLI. hideH SLS. hideH SLI. hideH SS. hideH SI.
      destruct MMY as (SRY & CURY & OPREY & (junkY & ORY) & MIY & STY & URY & INBY & PADY & FRRY & DLCY & SLCY & HPY
                       & LRY & AEFY & ERRvY & AUXY & IDSY & DSCY & DCFY & DFRY & SOY & TOTY & PBLY & PRY).
      pose proof BKY as (BY1 & BY2 & BY3 & BY4 & BY5 & BY6 & BY7 & BY8 & BY9 & BY10).
      assert (ZOY : 0 <= zlength (ZcU2StepU.u2_out y)) by apply zlength_nonneg.
      pose proof (ZcU2StepU.srep_zrng _ _ _ _ _ _ _ SRY) as (ZR1 & ZR2 & ZR3 & ZR4).
      pose proof CURY as (CNIY & CAIY & CNOY & CAOY).
      pose proof CAIY as CAI4. replace (SP + AddrU.o_z_stream__avail_in) with (SP + 8) in CAI4 by lia.
      pose proof CAOY as CAO4. replace (SP + AddrU.o_z_stream__avail_out) with (SP + 32) in CAO4 by lia.
      pose proof (tot_inf _ _ _ _ _ _ _ SRY) as TOTC.
      replace (SP + AddrU.o_z_stream__total_out) with (SP + 40) in TOTC by lia.
      (* the frame's stk at m4: the stream (112 bytes), the saves *)
      assert (FST4 : stk psegs m4 SP (bv_unsigned sp)).
      { pose proof (ZcC2MainU.stk_of_wr_at_above m4 _ _ (SRWR _ _ _ _ _ _ _ SRY) ltac:(clear - SPB; lia) ltac:(clear; lia)) as SC.
        pose proof (stk_of_rw_cells psegs m4 _ _ FRRY) as SD. cbn [cells_size csize] in SD.
        replace (SP + 112 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SD by (clear - SPB; lia).
        replace (SP + 112) with (SP + 112) in SC by (clear; lia).
        exact (stk_merge psegs m4 SP (SP + 112) (bv_unsigned sp) SC SD ltac:(clear - SPB; lia)). }
      (* ---- the exit (+0x118): *sourceLen -= len + avail_in, *destLen -= left + avail_out, then inflateEnd ---- *)
      assert (AIR : 0 <= u2_avail_in y < 2^32) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (AOR : 0 <= u2_avail_out y < 2^32) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (LENR : 0 <= u2_len y < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (LFR : 0 <= u2_left y < 2^64) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (LNR : 0 <= u2_len y + u2_avail_in y < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      assert (LAR : 0 <= u2_left y + u2_avail_out y < 2^64) by (clear - BY5 BY6 BY7 DL ZOY; zl; lia).
      assert (DVE : dlen - (u2_left y + u2_avail_out y) = zlength (ZcU2StepU.u2_out y)) by (clear - BY7; zl; lia).
      assert (SLR : 0 <= zlength inb - (u2_len y + u2_avail_in y) < 2^64) by (clear - BY1 BY2 BY3 BY4 INL; zl; lia).
      to_evt.
      apply (ZcU2TopU.u2_exit _ m4 F4 fc4 ra4 gp tp q04 t14 t24 a14 a24 a34 a44 a54 a64 a74 (Z_to_bv 64 U2_MAX) s5 s6 s7 s8 s9 s10 s11
               t34 t44 t54 t64 SP dlc slc (u2_len y) (u2_left y) (u2_err y) (u2_avail_in y) (u2_avail_out y) (zlength inb) dlen
               MIY CAI4 CAO4 SLCY DLCY AIR AOR LENR LFR ltac:(clear - LI INL; lia) ltac:(clear - DL; lia) ERNG
               ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) ltac:(unfold ZcC2MainU.hide in AP6; clear - AP6; lia)).
      intros m5 a15 a25 a35 s3n MI5 MU5 WM5 SLC5 DLC5 ES3N. apply evt_done. subst s3n.
      rewrite DVE in DLC5.
      (* ---- inflateEnd (HK_ZC), the rc, the post ---- *)
      {
        assert (W5OUT : ZcC2LoopU.wout [(slc, slc + 8); (dlc, dlc + 8)]).
        { unfold ZcC2LoopU.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [exact SLCIMG| exact DLCIMG]. }
        assert (W5F : forall A n, SP <= A -> A + n <= bv_unsigned sp -> disjoint_from [(slc, slc + 8); (dlc, dlc + 8)] A n).
        { intros A n HA1 HA2. apply ZcC2LoopU.Forall_disjoint. unfold ZcC2MainU.hide in DLS, SLS.
          constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - HA1 HA2 DLS SLS SPB; lia. }
        (* ---- the stream and the caller's facts at m5 ---- *)
        assert (SR5 : ZiRepU.srep_inf_h ZRepU.HK_ZC m5 (bmap (d_blocks d2) LBL2) ZcU2LoopU.HA0 (SP) (u2_z y) (u2_s y)).
        { apply (ZiLawsHkU.curi_hk ZRepU.HK_ZC m4 m5 _ _ _ _ _ ltac:(cbv; discriminate) SRY).
          - intros a Ha. apply MU5.
            destruct Ha as [[Hs _]|(b & blk & _ & Lb & Hr)].
            + unfold fp_strm in Hs.
              match type of Hs with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in Hs end.
              rewrite wa_unsigned by (clear - Hs SPB; lia). cbn [outside]. unfold ZcC2MainU.hide in DLS, SLS. clear - Hs DLS SLS SPB.
              split; [lia| split; [lia| exact I]].
            + pose proof (bmap_In _ _ _ _ Lb) as INNL.
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HPY (in_or_app _ _ _ (or_intror INNL))) as (B0 & _ & _ & B4 & _).
              pose proof (ZcC2MainU.rcr_apart_new st2 LB LBL2 m4 (bv_unsigned sp) dlc 8 blk HPY RDLC ltac:(clear - SPB AL; lia) INNL)
                as APD.
              pose proof (ZcC2MainU.rcr_apart_new st2 LB LBL2 m4 (bv_unsigned sp) slc 8 blk HPY RSLC ltac:(clear - SPB AL; lia) INNL)
                as APS.
              rewrite wa_unsigned by (clear - Hr B0 B4 AL SPB; lia). cbn [outside]. clear - Hr APD APS.
              split; [lia| split; [lia| exact I]].
          - exists (Z_to_bv 64 (src + u2_in_pos y)), (Z_to_bv 64 (u2_avail_in y)), (Z_to_bv 64 (dst + zlength (ZcU2StepU.u2_out y))),
              (Z_to_bv 64 (u2_avail_out y)).
            unfold ZdLawsU.zs_cur.
            split; [eapply rw_cells_transport; [exact CNIY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            split; [eapply rw_cells_transport; [exact CAIY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            split; [eapply rw_cells_transport; [exact CNOY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]|].
            eapply rw_cells_transport; [exact CAOY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]. }
        assert (HP5 : RHEAP st2 (LB ++ LBL2) m5).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HPY| exact MU5| exact WM5|].
          constructor; [| constructor; [| constructor]].
          - exact (@ZcC2MainU.rcr_write_ok rc (LB ++ LBL2) (bv_unsigned sp) slc 8
                     (ZcC2MainU.rcr_weaken LB LBL2 _ _ slc 8 RSLC (Z.le_refl _)) ltac:(clear - SPB AL; lia)).
          - exact (@ZcC2MainU.rcr_write_ok rc (LB ++ LBL2) (bv_unsigned sp) dlc 8
                     (ZcC2MainU.rcr_weaken LB LBL2 _ _ dlc 8 RDLC (Z.le_refl _)) ltac:(clear - SPB AL; lia)). }
        assert (ERR5 : rw_cells psegs m5 RERRNO [C4 errv2]).
        { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERRvY| exact MU5| exact WM5| exact W5OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
        assert (AUX5 : rauxv_ok m5 ab).
        { eapply rauxv_ok_frame; [exact AUXY| exact MU5| exact WM5|]. unfold RAUXV_CELL.
          constructor; [| constructor; [| constructor]]; cbn [fst snd];
            (split; [clear - SLCAB DLCAB SLC0 DLC0 SPB; lia|]); unfold ZcC2MainU.hide in SLI, DLI; [clear - SLI; lia| clear - DLI; lia]. }
        assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d2) by exact (ZcC2LoopU.aef_cells_frame_out m4 m5 _ d2 AEFY MU5 WM5 W5OUT).
        assert (ST5 : stk psegs m5 lo SP) by exact (U2Kit.stk_wmono m4 m5 lo SP STY ltac:(clear - SPB; lia) WM5).
        assert (FST5 : stk psegs m5 SP (bv_unsigned sp)) by exact (U2Kit.stk_wmono m4 m5 SP (bv_unsigned sp) FST4 ltac:(clear - SPB; lia) WM5).
        assert (SAV5 : rw_cells psegs m5 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_transport; [exact FRRY| exact MU5| exact WM5| apply W5F; cbn [cells_size csize]; clear - SPB; lia]. }
        pose proof (INFEND d2 st2 LB LBL2 m5 (Z_to_bv 64 (addr! (AddrU.f_uncompress2_z + 0x14c))) (Z_to_bv 64 SP) gp tp q04 t14 t24
                      (Z_to_bv 64 (u2_err y)) (Z_to_bv 64 slc)
                      a15 a25 a35 a44 a54 a64 a74 (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len y + u2_avail_in y)) (Z_to_bv 64 (u2_left y))
                      s5 s6 s7 s8 s9 s10 s11 t34 t44 t54 t64 F4 fc4 lo ab errv2 ZcU2LoopU.HA0 (u2_s y) (u2_z y) (SP)) as H1E.
        rewrite !unsigned_lit in H1E by (clear - SPB; lia).
        specialize (H1E SR5 HP5 LRY (proj2 IDSY) ERR5 AUX5 MI5 ST5 ATL ltac:(unfold ZiEndWalkU.IE_STACK_U; clear - SPB; lia)
                        ltac:(clear - SPB; lia) AB SPM TP eq_refl FRMY ltac:(left; clear - SPB; lia)
                        ltac:(unfold ZiStmtDU.ZSTRM_SIZE'; clear - SPB; lia) ltac:(right; clear; lia)).
        apply (ZcU2TopModelU.u2_rest_split psegs raw_malloc raw_free dlen (zlength inb) y d2 st2 _ QT _ H1E).
        intros r3 d3 st3 ms3 POSTE. cbv beta iota in POSTE.
        destruct POSTE as (t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & FRE & fcE & m6
                           & -> & FRME & EZR & EDE & HP6 & SO6 & MI6 & ST6 & ERR6 & AUX6 & SC6 & PR6).
        ret_pc_lits.
        (* inflateEnd freed every block of the loop's table *)
        assert (PF : Permutation (ZiEndWalkU.ie_frees (u2_s y)) (map fst (d_blocks d2)))
          by exact (Permutation_trans (ie_frees_perm (u2_s y)) (Permutation_sym PBLY)).
        destruct (ZcC2MainU.rems_all _ _ _ LRY (proj2 IDSY) PF) as [LR0 BR0].
        rewrite LR0, app_nil_r in HP6, PR6. rewrite BR0 in EDE.
        (* the frame at m6 *)
        assert (XST : forall a, ~ (SP + AddrU.o_z_stream__state <= a < SP + AddrU.o_z_stream__state + 8) <->
                                ~ (SP + 56 <= a < SP + 64)) by (intros a; split; intros N X; apply N; clear - X; lia).
        assert (SAV6 : rw_cells psegs m6 (SP + 112) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rpres_rw_cells; [exact PR6| exact SAV5| left; clear - SPB; lia|]. cbn [cells_size csize].
          intros a Ha. apply XST. clear - Ha; lia. }
        assert (FST6 : stk psegs m6 SP (bv_unsigned sp)).
        { pose proof (stk_split psegs m5 SP (SP + 56) (bv_unsigned sp) FST5 ltac:(clear - SPB; lia)) as [F1 F23].
          pose proof (stk_split psegs m5 (SP + 56) (SP + 64) (bv_unsigned sp) F23 ltac:(clear - SPB; lia)) as [_ F3].
          pose proof (stk_rpres _ _ _ m5 m6 _ _ PR6 F1 ltac:(clear; lia) ltac:(intros a Ha; apply XST; clear - Ha; lia)) as G1.
          pose proof (stk_rpres _ _ _ m5 m6 _ _ PR6 F3 ltac:(clear; lia) ltac:(intros a Ha; apply XST; clear - Ha; lia)) as G3.
          pose proof (stk_of_rw_cells psegs m6 _ _ SC6) as G2. cbn [cells_size csize] in G2.
          replace (SP + AddrU.o_z_stream__state) with (SP + 56) in G2 by (clear; lia).
          replace (SP + 56 + Z.of_nat (8 + 0)) with (SP + 64) in G2 by (clear; lia).
          exact (stk_merge psegs m6 SP (SP + 64) (bv_unsigned sp) (stk_merge psegs m6 SP (SP + 56) (SP + 64) G1 G2 ltac:(clear; lia)) G3
                   ltac:(clear - SPB; lia)). }
        (* ---- the rc (+0x14c .. the epilogue) ---- *)
        apply (ZcU2TopU.u2_rc _ m6 FRE fcE _ gp tp t0E t1E t2E (Z_to_bv 64 slc) _ a1E a2E a3E a4E a5E a6E a7E (Z_to_bv 64 U2_MAX)
                 (Z_to_bv 64 (u2_left y)) s5 s6 s7 s8 s9 s10 s11 t3E t4E t5E t6E ra s0 s1 s2 s3 s4 SP (u2_err y)
                 (u2_len y + u2_avail_in y) SAV6 ltac:(clear - SPB; lia) ltac:(clear - SPB; lia) ERNG LNR).
        intros a1F. apply evt_done.
        (* ---- uncompress2_z's post ---- *)
        assert (URES : ZcU2TopModelU.u2_res dlen (zlength inb) y =
                       ((if u2_err y =? Z_STREAM_END then Z_OK
                         else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                         else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0) then Z_DATA_ERROR
                         else u2_err y),
                        ZcU2StepU.u2_out y, zlength (ZcU2StepU.u2_out y), zlength inb - (u2_len y + u2_avail_in y))).
        { unfold ZcU2TopModelU.u2_res. cbv zeta.
          rewrite (ZIface.wrap64_id (u2_len y + u2_avail_in y) LNR), (ZIface.wrap64_id (u2_left y + u2_avail_out y) LAR).
          rewrite DVE.
          rewrite (ZIface.wrap64_id (zlength (ZcU2StepU.u2_out y))) by (clear - ZOY BY5 BY6 BY7 DL; zl; lia).
          rewrite (ZIface.wrap64_id (zlength inb - (u2_len y + u2_avail_in y)) SLR).
          reflexivity. }
        rewrite URES. unfold QT. cbv beta iota. unfold ZcStmtDU.zc_postu. cbn [fst snd].
        rewrite HSP, Z_to_bv_bv_unsigned.
        assert (RTOT : rpres LB (bv_unsigned sp) (ZcStmtDU.zcX dst dlen dlc slc) m m6).
        { eapply rpres_trans; [exact PRY|]. eapply rpres_trans.
          - apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m4 m5 _ MU5 WM5). intros a Ha HC NX. cbn [outside].
            split; [intros Hin; apply NX; unfold ZcStmtDU.zcX; right; right; left; split; [clear - SLC0; lia| exact Hin]|].
            split; [intros Hin; apply NX; unfold ZcStmtDU.zcX; right; left; exact Hin| exact I].
          - eapply ZcC2MainU.rpres_restrict.
            + eapply rpres_weaken; [exact PR6| clear - SPB; lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
            + intros a Ha HC Xa. cbv beta in Xa. exfalso.
              exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(clear - Xa SPB; lia) HC). }
        assert (DLC6 : rw_cells psegs m6 dlc [C8 (Z_to_bv 64 (zlength (ZcU2StepU.u2_out y)))]).
        { eapply rpres_rw_cells; [exact PR6| exact DLC5| apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDLC); clear - SPB; lia|].
          cbn [cells_size csize]. intros a Ha. apply XST. unfold ZcC2MainU.hide in DLS. clear - Ha DLS SPB; lia. }
        assert (SLC6 : rw_cells psegs m6 slc [C8 (Z_to_bv 64 (zlength inb - (u2_len y + u2_avail_in y)))]).
        { eapply rpres_rw_cells; [exact PR6| exact SLC5| apply (ZcC2MainU.rcr_lower _ _ _ _ _ RSLC); clear - SPB; lia|].
          cbn [cells_size csize]. intros a Ha. apply XST. unfold ZcC2MainU.hide in SLS. clear - Ha SLS SPB; lia. }
        assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d2).
        { eapply (ZcC2MainU.aef_cells_rpres _ _ _ m5 m6 d2 AEF5 PR6). intros a Ha. apply XST.
          unfold PAEF_EXT, PAEF_BLOCK in Ha. clear - Ha SPB; lia. }
        assert (RCR : -2^31 <= (if u2_err y =? Z_STREAM_END then Z_OK
                                else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                                else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0) then Z_DATA_ERROR
                                else u2_err y) < 2^31).
        { clear - ERNG. destruct (u2_err y =? Z_STREAM_END); cbv iota; [unfold Z_OK; lia|].
          destruct (u2_err y =? Z_NEED_DICT); cbv iota; [unfold Z_DATA_ERROR; lia|].
          destruct (_ && _); cbv iota; [unfold Z_DATA_ERROR; lia| exact ERNG]. }
        (* the caller's dest (zlib 1.4: on every path) *)
          assert (OUT4 : rw_cells psegs m4 dst ([CB (length (ZcU2StepU.u2_out y)) (to_bytes (ZcU2StepU.u2_out y))]
                                                 ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepU.u2_out y))) junkY])).
          { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m4 dst _ _)). cbn [cells_size csize]. rewrite Nat.add_0_r.
            split; [exact OPREY|]. exact ORY. }
          assert (CS : Z.of_nat (cells_size ([CB (length (ZcU2StepU.u2_out y)) (to_bytes (ZcU2StepU.u2_out y))]
                                              ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepU.u2_out y))) junkY])) = dlen).
          { cbn [cells_size csize app]. rewrite Nat.add_0_r. clear - BY5 BY6 BY7 ZOY. zl. lia. }
          assert (OUT6 : rw_cells psegs m6 dst ([CB (length (ZcU2StepU.u2_out y)) (to_bytes (ZcU2StepU.u2_out y))]
                                                 ++ [CB (Z.to_nat (dlen - zlength (ZcU2StepU.u2_out y))) junkY])).
          { eapply rpres_rw_cells; [exact PR6| |rewrite CS; apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDST); clear - SPB; lia|].
            - eapply rw_cells_transport; [exact OUT4| exact MU5| exact WM5|]. apply ZcC2LoopU.Forall_disjoint. rewrite CS.
              unfold ZcC2MainU.hide in AP2, AP4.
              constructor; [| constructor; [| constructor]]; cbn [fst snd]; [clear - AP4; lia| clear - AP2; lia].
            - rewrite CS. intros a Ha. apply XST. unfold ZcC2MainU.hide in DS'. clear - Ha DS' SPB; lia. }
          exists t0E, t1E, t2E, a1F, a2E, a3E, a4E, a5E, a6E, a7E, t3E, t4E, t5E, t6E, FRE, fcE, m6, errv2, junkY.
          split; [reflexivity|]. split; [exact FRME|]. split; [exact HP6|]. split; [rewrite SO6; exact SOY|].
          split; [rewrite EDE; rewrite <- DFRY; destruct d2; reflexivity|].
          split; [rewrite EDE, ZcC2MainU.sdb_alloc, ZcC2MainU.sda_alloc; unfold ZcStmtDU.ZC_TICKS; clear - TKY; lia|].
          split.
          { apply (ZcC2MainU.aef_cells_eqd m6 d2); [exact AEF6| | |]; rewrite EDE; destruct d2; reflexivity. }
          split; [exact MI6|]. split; [exact (stk_merge psegs m6 lo SP (bv_unsigned sp) ST6 FST6 ltac:(clear - SPB; lia))|].
          split; [exact ERR6|]. split; [exact AUX6|].
          split; [clear - BY5 BY6 BY7 ZOY; zl; lia|]. split; [exact BY10|].
          split; [exact OUT6|].
          split; [exact DLC6|].
          split; [intros _; exact SLC6|].
          split; [exact RTOT|]. split; [exact RCR|].
          split; [intros _; reflexivity|].
          split; [clear - BY5 BY6 BY7 ZOY; zl; lia|].
          exact SLR. }
  Qed.

  (* The disjunctive premises stay hidden in the two wrapper proofs (ZcC2MainU.hide), as in the inner proof: a `lia`
     that sees them all case-splits on every one (fourteen in uncompress2's wrapper: the first cut overflowed the
     stack at the inner call's premises). lw1 / lw2 / lw3 open the named ones for ONE arithmetic goal. *)
  Ltac lw1 H := let X := fresh "UH" in unhide H X; LiaFastL.alia.
  Ltac lw2 H1 H2 := let X := fresh "UH" in let Y := fresh "UH" in unhide H1 X; unhide H2 Y; LiaFastL.alia.
  Ltac lw3 H1 H2 H3 :=
    let X := fresh "UH" in let Y := fresh "UH" in let Z := fresh "UH" in unhide H1 X; unhide H2 Y; unhide H3 Z; LiaFastL.alia.

  (* zlib 1.4 (      ,           ): uncompress2 is a 48-byte wrapper over uncompress2_z (ZcU2TopU.u2w_pro / u2w_epi): it
     copies *sourceLen and *destLen into its own frame words at sp - 40 and sp - 32, calls uncompress2_z on those words,
     and copies both back. ZcStmtDU.uncompress2_stmtU (the statement the arm takes) from the inner statement above: the
     inner call runs at sp - 48 with both length cells stack words above its own sp. *)
  Theorem uncompress2_proof : ZcStmtDU.uncompress2_stmtU.
  Proof.
    unfold ZcStmtDU.uncompress2_stmtU, ZcStmtDU.U_UNCOMPRESS2.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src slc dlen inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 SLC SLC8 SLC0 RSRC RDST RDLC RSLC AP1 AP2 AP3 AP4 AP5 AP6
           UR DSTIMG PAD DLCIMG SLCIMG SRCIMG DSTAB DLCAB SLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDU.ZC_STACK_U in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH AP4. hideH AP5. hideH AP6. hideH DSTIMG. hideH DLCIMG. hideH SLCIMG. hideH SRCIMG.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo slc 8 HP RSLC ltac:(lia) ATL ltac:(lia)) as (SSEP & _). hideH SSEP.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia)) as (RSEP & _). hideH RSEP.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
    (* the wrapper's prologue, to uncompress2_z's entry *)
    to_evt.
    apply (ZcU2TopU.u2w_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc slc dlen (zlength inb) MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP SLC SLC0 SLC8 ltac:(lia) SSEP).
    intros m1 j0 MI1 ST1 FR1 DLC1 SLC1 MU1 WM1. apply evt_done.
    (* ---- the caller's facts at m1: the prologue wrote its frame only ---- *)
    assert (W1OUT : ZcC2LoopU.wout [(bv_unsigned sp + -48, bv_unsigned sp)]).
    { unfold ZcC2LoopU.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopU.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopU.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 RSEP. }
    assert (PAD1 : bytes_at psegs m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 RSEP. }
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopU.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
    (* the wrapper's frame, in its four parts *)
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [CB 8 j0]
                    [C8 (Z_to_bv 64 (zlength inb)); C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FJ1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -40) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 (zlength inb))] [C8 (Z_to_bv 64 dlen); C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FL1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -32) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s1; C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FS1 by (cbn; lia) end.
    (* ---- the inner call ---- *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    pose proof (uncompress2z_proof d st LB m1 (Z_to_bv 64 (addr! (AddrU.f_uncompress2 + 0x4c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
                  t0 t1 t2 (Z_to_bv 64 slc) (Z_to_bv 64 dlc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -32) src (bv_unsigned sp + -40) dlen inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply ZcC2MainU.implM_post_evt.
    - (* the inner call's premises, in four sentences by kind (   ,          mirroring          's ed.2b of the DP twin;
         the same alternatives as one `first`, any order) *)
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact FL1 | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG | exact PAD1
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (ZcC2MainU.rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDST); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 RSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      (*     (        ): this sentence gets ten goals (stack bound, `<= ab`, `mod`, `0 <`, rclient_range's first
         disjunct); each needs one or two facts: those first, the full-context alternatives after them *)
      all: first [ (unfold ZcStmtDU.ZC_STACK_U; clear - LOSP; lia) | (clear - SPAB; lia) | (clear - SP16; lia)
                 | (clear - AL ATL LOSP; lia) | (left; clear; lia)
                 | (unfold ZcStmtDU.ZC_STACK_U; LiaFastL.alia) | LiaFastL.alia | (lw1 TSEP) | (lw1 RSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[[rcv out] dlen'] slen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDU.zc_postu in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & junk'
                        & -> & FRM' & HP2 & SO2 & ED2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & PR2
                        & RCR & DLE & DLR2 & SLR2).
      specialize (SLC2 ltac:(lia)).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
      (* the frame at m2: the junk and the saved words by the call's frame law, the two length words by its post *)
      assert (FJ2 : rw_cells psegs m2 (bv_unsigned sp + -48) [CB 8 j0]).
      { eapply rpres_rw_cells; [exact PR2| exact FJ1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FS2 : rw_cells psegs m2 (bv_unsigned sp + -24) [C8 s1; C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -48)
                      [CB 8 j0; C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [CB 8 j0]
                        [C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra])). split; [exact FJ2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -40) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 slen')] [C8 (Z_to_bv 64 dlen'); C8 s1; C8 s0; C8 ra])).
        split; [exact SLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -32) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s1; C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegs m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
      assert (SLO2 : rw_cells psegs m2 slc [C8 (Z_to_bv 64 (zlength inb))]).
      { eapply rpres_rw_cells; [exact PR2| exact SLC1| apply (ZcC2MainU.rcr_lower _ _ _ _ _ RSLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw3 AP4 SSEP SLCIMG. }
      (* the copies out and the epilogue *)
      apply (ZcU2TopU.u2w_epi _ m2 FR' fc' _ gp tp t0' t1' t2' _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 s1 (Z_to_bv 64 dlen) (Z_to_bv 64 (zlength inb)) (bv_unsigned sp + -48) dlc slc dlen' slen' j0
               MI2 FR2 DLO2 SLO2 ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) SLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP) ltac:(lw1 SSEP) ltac:(lw1 AP6)).
      intros m3 a1'' a2'' MI3 MU3 WM3 DLC3 SLC3. apply evt_done.
      (* ---- uncompress2's post, at the caller's sp ---- *)
      unfold ZcStmtDU.zc_postu.
      replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopU.wout [(slc, slc + 8); (dlc, dlc + 8)]).
      { unfold ZcC2LoopU.wout. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [exact SLCIMG| exact DLCIMG]. }
      exists t0', t1', t2', a1'', a2'', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, errv', junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor; [| constructor]].
        - exact (@ZcC2MainU.rcr_write_ok rc LB (bv_unsigned sp) slc 8 RSLC ltac:(lia)).
        - exact (@ZcC2MainU.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact SO2|]. split; [exact ED2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopU.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegs m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor; [| constructor]]; cbn [fst snd]; [lw1 SSEP| lw1 DSEP]. }
      split.
      { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor; [| constructor]]; cbn [fst snd]; (split; [LiaFastL.alia|]); [lw1 SLCIMG| lw1 DLCIMG]. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopU.Forall_disjoint.
        constructor; [| constructor; [| constructor]]; cbn [fst snd cells_size csize]; unfold zlength in *; [lw1 AP4| lw1 AP2]. }
      split; [exact DLC3|].
      split; [intros _; exact SLC3|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        - (* the prologue wrote the wrapper's frame only *)
          apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        - (* the inner call: its two length words are the wrapper's, not client addresses of the caller *)
          eapply ZcC2MainU.rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDU.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[[_ Xa]|Xa]]]; [left; exact Xa| | | right; right; right; exact Xa];
              exfalso; exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        - (* the copies out wrote *sourceLen and *destLen *)
          apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside].
          split; [intros Hin; apply NX; unfold ZcStmtDU.zcX; right; right; left; split; [lia| exact Hin]|].
          split; [intros Hin; apply NX; unfold ZcStmtDU.zcX; right; left; exact Hin| exact I]. }
      split; [exact RCR|]. split; [exact DLE|]. split; [exact DLR2|]. exact SLR2.
  Qed.

  (* zlib 1.4 (      ,           ): uncompress is a 32-byte wrapper over uncompress2_z (ZcU2TopU.uw_pro / uw_epi): sourceLen
     BY VALUE goes to its frame word at sp - 32 (the inner call's own sp), *destLen to sp - 24; it calls uncompress2_z on
     those words and copies *destLen back. ZcStmtDU.uncompress_stmtU (NEW at 1.4: the arm's flag-clear branch) from the
     inner statement: no sourceLen cell of the caller's, so the post is at slc = 0. *)
  Theorem uncompress_proof : ZcStmtDU.uncompress_stmtU.
  Proof.
    unfold ZcStmtDU.uncompress_stmtU, ZcStmtDU.U_UNCOMPRESS.
    intros d st LB m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab dst dlc src dlen inb junk errv
           HP AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RA2 FRM DS32 DAN DAT DCF
           INB INBB INL SRC0 DSTC DL DST0 DLC DLC8 RSRC RDST RDLC AP1 AP2 AP3
           UR DSTIMG PAD DLCIMG SRCIMG DSTAB DLCAB SRCAB.
    pose proof (@ATOP_lo rc) as AL. unfold ZcStmtDU.ZC_STACK_U in LOSP.
    hideH AP1. hideH AP2. hideH AP3. hideH DSTIMG. hideH DLCIMG. hideH SRCIMG.
    assert (LI : 0 <= zlength inb) by apply zlength_nonneg.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dlc 8 HP RDLC ltac:(lia) ATL ltac:(lia)) as (DSEP & DLC0). hideH DSEP.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo (src - 4) (zlength inb + 4) HP RSRC ltac:(lia) ATL ltac:(lia)) as (RSEP & _). hideH RSEP.
    destruct (ZcC2MainU.rcr_side st LB m (bv_unsigned sp) lo dst dlen HP RDST ltac:(lia) ATL ltac:(lia)) as (TSEP & _). hideH TSEP.
    (* the wrapper's prologue, to uncompress2_z's entry *)
    to_evt.
    apply (ZcU2TopU.uw_pro _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen (zlength inb) MI ST ltac:(lia) SP16 ltac:(lia)
             DLC DLC0 DLC8 ltac:(lia) DSEP).
    intros m1 MI1 ST1 FR1 DLC1 MU1 WM1. apply evt_done.
    (* ---- the caller's facts at m1: the prologue wrote its frame only ---- *)
    assert (W1OUT : ZcC2LoopU.wout [(bv_unsigned sp + -32, bv_unsigned sp)]).
    { unfold ZcC2LoopU.wout. constructor; [| constructor]. cbn [fst snd]. right. lia. }
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [| constructor]. left. cbn [fst]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d) by exact (ZcC2LoopU.aef_cells_frame_out m m1 _ d AEF MU1 WM1 W1OUT).
    assert (UR1 : ArmStmtP.prelro_cells0 m1) by exact (ZcC2LoopU.urelro_frame_out m m1 _ UR MU1 W1OUT).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR| exact MU1| exact WM1| exact W1OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [| constructor]. cbn [fst snd]. split; [lia|]. right; lia. }
    assert (INB1 : bytes_at psegs m1 src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU1|]. unfold to_bytes. rewrite length_map.
      apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. unfold zlength in *. lw1 RSEP. }
    assert (PAD1 : bytes_at psegs m1 (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU1|]. cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
      apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 RSEP. }
    assert (DST1 : rw_cells psegs m1 dst [CB (Z.to_nat dlen) junk]).
    { eapply rw_cells_transport; [exact DSTC| exact MU1| exact WM1|]. apply ZcC2LoopU.Forall_disjoint.
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
      constructor; [| constructor]. cbn [fst snd]. lw1 TSEP. }
    (* the wrapper's frame, in its three parts *)
    pose proof FR1 as FRS.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 (zlength inb))] [C8 (Z_to_bv 64 dlen); C8 s0; C8 ra])) in FRS.
    destruct FRS as [FL1 FRS].
    match type of FRS with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) in FRS by (cbn; lia) end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m1 _ [C8 (Z_to_bv 64 dlen)] [C8 s0; C8 ra])) in FRS.
    destruct FRS as [FD1 FS1].
    match type of FS1 with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) in FS1 by (cbn; lia) end.
    (* ---- the inner call ---- *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    pose proof (uncompress2z_proof d st LB m1 (Z_to_bv 64 (addr! (AddrU.f_uncompress + 0x34))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp
                  t0 t1 t2 (Z_to_bv 64 dlc) s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                  lo ab dst (bv_unsigned sp + -24) src (bv_unsigned sp + -32) dlen inb junk errv) as INNER.
    rewrite !USP in INNER.
    eapply ZcC2MainU.implM_post_evt.
    - (* the inner call's premises, in four sentences by kind (   ,          mirroring          's ed.2b of the DP twin;
         the same alternatives as one `first`, any order) *)
      apply INNER; clear INNER;
        try first [ exact HP1 | exact AEF1 | exact ERR1 | exact AUX1 | exact MI1 | exact ST1 | exact ATL | exact AB | exact TP | exact FRM
              | exact DS32 | exact DAN | exact DAT | exact DCF | exact INB1 | exact INBB | exact INL | exact SRC0 | exact DST1
              | exact DL | exact DST0 | exact FD1 | exact FL1 | exact AP1 | exact UR1 | exact DSTIMG | exact SRCIMG | exact PAD1
              | exact DSTAB | exact SRCAB ].
      all: try first [ (apply (ZcC2MainU.rcr_lower _ _ _ _ _ RSRC); LiaFastL.alia) | (apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDST); LiaFastL.alia)
                     | (lazymatch goal with |- _ mod 2 = 0 => vm_compute; reflexivity end) ].
      all: try (lazymatch goal with |- _ \/ _ =>
                  first [ (lw1 TSEP) | (lw1 RSEP) | (left; LiaFastL.alia) | (right; LiaFastL.alia) ] end).
      (*     (        ): this sentence gets ten goals (stack bound, `<= ab`, `mod`, `0 <`, rclient_range's first
         disjunct); each needs one or two facts: those first, the full-context alternatives after them *)
      all: first [ (unfold ZcStmtDU.ZC_STACK_U; clear - LOSP; lia) | (clear - SPAB; lia) | (clear - SP16; lia)
                 | (clear - AL ATL LOSP; lia) | (left; clear; lia)
                 | (unfold ZcStmtDU.ZC_STACK_U; LiaFastL.alia) | LiaFastL.alia | (lw1 TSEP) | (lw1 RSEP)
                 | (left; LiaFastL.alia) | (right; LiaFastL.alia) ].
    - intros [[[[rcv out] dlen'] slen'] d'] st' ms' POST. cbv beta iota in POST. unfold ZcStmtDU.zc_postu in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2 & errv' & junk'
                        & -> & FRM' & HP2 & SO2 & ED2 & TK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & OL2 & OB2 & OUT2 & DLC2 & SLC2 & PR2
                        & RCR & DLE & DLR2 & SLR2).
      specialize (SLC2 ltac:(lia)).
      ret_pc_lits. rewrite ?USP in ST2. rewrite ?USP in PR2.
      (* the frame at m2: the saved words by the call's frame law, the two length words by its post *)
      assert (FS2 : rw_cells psegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
      { eapply rpres_rw_cells; [exact PR2| exact FS1| left; cbn [cells_size csize]; lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw1 TSEP. }
      assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra]).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 slen')] [C8 (Z_to_bv 64 dlen'); C8 s0; C8 ra])).
        split; [exact SLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -24) by (cbn; lia) end.
        apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 dlen')] [C8 s0; C8 ra])). split; [exact DLC2|].
        match goal with |- rw_cells _ _ ?A _ => replace A with (bv_unsigned sp + -16) by (cbn; lia) end. exact FS2. }
      assert (DLO2 : rw_cells psegs m2 dlc [C8 (Z_to_bv 64 dlen)]).
      { eapply rpres_rw_cells; [exact PR2| exact DLC1| apply (ZcC2MainU.rcr_lower _ _ _ _ _ RDLC); lia|].
        cbn [cells_size csize]. intros a Ha X. unfold ZcStmtDU.zcX, PAEF_BLOCK in X. lw3 AP2 DSEP DLCIMG. }
      (* the copy out and the epilogue *)
      apply (ZcU2TopU.uw_epi _ m2 FR' fc' _ gp tp t0' t1' t2' s1 _ a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' ra s0 (Z_to_bv 64 dlen) (Z_to_bv 64 slen') (bv_unsigned sp + -32) dlc dlen'
               MI2 FR2 DLO2 ltac:(LiaFastL.alia) ltac:(LiaFastL.alia) DLC0 ltac:(LiaFastL.alia) ltac:(lw1 DSEP)).
      intros m3 a1'' MI3 MU3 WM3 DLC3. apply evt_done.
      (* ---- uncompress's post, at the caller's sp ---- *)
      unfold ZcStmtDU.zc_postu.
      replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) by ring. rewrite Z_to_bv_bv_unsigned.
      assert (W3OUT : ZcC2LoopU.wout [(dlc, dlc + 8)]).
      { unfold ZcC2LoopU.wout. constructor; [| constructor]. cbn [fst snd]. exact DLCIMG. }
      exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, errv', junk'.
      split; [reflexivity|]. split; [exact FRM'|].
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor].
        exact (@ZcC2MainU.rcr_write_ok rc LB (bv_unsigned sp) dlc 8 RDLC ltac:(lia)). }
      split; [exact SO2|]. split; [exact ED2|]. split; [exact TK2|].
      split; [exact (ZcC2LoopU.aef_cells_frame_out m2 m3 _ d' AEF2 MU3 WM3 W3OUT)|].
      split; [exact MI3|].
      split.
      { pose proof (stk_of_rw_cells psegs m2 _ _ FR2) as SB.
        match type of SB with stk _ _ _ ?B => replace B with (bv_unsigned sp) in SB by (cbn; lia) end.
        pose proof (stk_merge psegs m2 lo (bv_unsigned sp + -32) (bv_unsigned sp) ST2 SB ltac:(lia)) as ST2'.
        eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3|].
        apply ZcC2LoopU.Forall_disjoint. constructor; [| constructor]. cbn [fst snd]. lw1 DSEP. }
      split.
      { eapply ZcC2LoopU.rw_cells_img_frame; [exact ERR2| exact MU3| exact WM3| exact W3OUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [| constructor]. cbn [fst snd]. split; [lia|]. lw1 DLCIMG. }
      split; [exact OL2|]. split; [exact OB2|].
      split.
      { eapply rw_cells_transport; [exact OUT2| exact MU3| exact WM3|]. apply ZcC2LoopU.Forall_disjoint.
        constructor; [| constructor]. cbn [fst snd cells_size csize]. unfold zlength in *. lw1 AP2. }
      split; [exact DLC3|].
      split; [intros C; exfalso; exact (C eq_refl)|].
      split.
      { eapply rpres_trans; [| eapply rpres_trans].
        - (* the prologue wrote the wrapper's frame only *)
          apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m m1 _ MU1 WM1). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        - (* the inner call: its two length words are the wrapper's, not client addresses of the caller *)
          eapply ZcC2MainU.rpres_restrict.
          + eapply rpres_weaken; [exact PR2| lia| intros b Hb; exact Hb| intros a Xa; exact Xa].
          + intros a Ha HC Xa. unfold ZcStmtDU.zcX in Xa |- *.
            destruct Xa as [Xa|[Xa|[[_ Xa]|Xa]]]; [left; exact Xa| | | right; right; right; exact Xa];
              exfalso; exact (ZcC2MainU.stack_not_client st LB m (bv_unsigned sp) a HP ltac:(LiaFastL.alia) HC).
        - (* the copy out wrote *destLen *)
          apply (ZcC2MainU.rpres_of_munch_gen _ _ _ m2 m3 _ MU3 WM3). intros a Ha HC NX. cbn [outside]. split; [| exact I].
          intros Hin. apply NX. unfold ZcStmtDU.zcX. right; left. exact Hin. }
      split; [exact RCR|]. split; [exact DLE|]. split; [exact DLR2|]. exact SLR2.
  Qed.
End Main.
