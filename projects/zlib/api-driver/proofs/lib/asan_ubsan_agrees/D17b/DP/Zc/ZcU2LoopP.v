(* zlib 1.4 (      ,           ): PORTED to the 1.4 image's uncompress2_z by                      from the 1.3.1 text
   (md5         ): the 160-byte frame with the z_stream at sp, six saved words at sp + 112, no       byte (the
   output is the caller's dest whatever *destLen is; cap may be 0; *destLen keeps dlen through the loop), the loop's
   code 0x14 lower with s2 = the cap, s3 = len, s4 = left and s5 the caller's. NEW lemma u2_client_end. *)
(* mmap-port            (           uncompress2's machine loop and top are mmap-port's; unit-d keeps the model side):
   started from unit-d's partial file          (unit-d         "take it as yours"). Since then: the 2^31 bounds
   (                   ), urelro in u2_mem (inflate r13), the frame's first 8 bytes in u2_mem, the counter over a
   tick ([u2_tkt]), and the model step [U2_STEP] as a named hypothesis (unit-d's (a),        item 3). *)
(** * DU/Zc/ZcU2LoopP: uncompress2's inflate loop on U (unit-d, ZC_U). The machine loop

      do { if (avail_out == 0) refill out; if (avail_in == 0) refill in; err = inflate(&stream, Z_NO_FLUSH); }
      while (err == Z_OK);

    (uncompress2+0xc4 .. +0x12c on the UBSan image, the stream at uncompress2's sp + 8) against the model's
    [uncompress2_hloop] under the loop's zliftD (ZcU2LiftU.u2_iter splits it at each pass's inflate call).
    - Each call is ZiStmtHkP.inflate_stmtP_h at the zc hook instance (HI_ZC).
    - After the first call, INF_STUCK puts every call in PRIME_UNDERFLOW's size case: the previous call used up its
      input or its room, and the refills have nothing more to give. The first call uses the 4 zero bytes below the
      source (ZcStmtDP r3).
    - The trips are bounded by the measure [u2M] (INF_STUCK's progress conjunct).
    - The state keeps CAR (CAR_INFLATE: car_inflate's text) and JST (ZLogUncompress, through inflate_h0_post).
    - total_out stays the bytes written (TOT_INFLATE), for uncompress2's *destLen.
    INF_STUCK, CAR_INFLATE and TOT_INFLATE are Section hypotheses here, and UI_INFLATE (INFL_CONSUMED, mmap-port
                the call's 0 <= zr_consumed comes from the never-primed model state, since inflate's post now says -4 <=). *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiLawsHkP ZiStmtHkP ZiStmtHk0P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require InflPadAt.   (*        PAD_OBLIV: pad_at, pad_at_slice *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcStmtDP ZcC2LoopP ZcC2MainP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress.   (* JST, inflate_h0_post: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the header-id map of the zc stream: none (head 0) *)
(** the z_stream's counters, from its representation (ZcU2StepU.srep_zrng over ZiRepP) *)
Lemma srep_zrngP : forall hk m L HA pv z s, ZiRepP.srep_inf_h hk m L HA pv z s -> ZcU2StepU.zrng z.
Proof.
  intros hk m L HA pv z s (s' & _ & S & W & h & ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R1 & R2 & R3 & R4 & _). unfold ZcU2StepU.zrng. auto.
Qed.

Definition HA0 : Z -> option Z := fun _ => None.

(** the loop's two call sites return to +0xd8 and +0x11c; its head is +0x120 *)
Definition u2_pc (x : u2st) : Z :=
  if u2_avail_out x =? 0 then addr! (AddrP.f_uncompress2_z + 0xbc) else addr! (AddrP.f_uncompress2_z + 0xa0).

Ltac unhide H X := pose proof H as X; unfold ZcC2MainP.hide in X.
(** a two-window Forall, without constructor's backtracking (which hides the real failure) *)
Ltac fa2 := apply List.Forall_cons; [| apply List.Forall_cons; [| apply List.Forall_nil]].
(** ZcU2StepU states its facts with ZIface.zlength, this file and ZiStmtHkP with Prelim.zlength: the same function *)
Ltac zl := unfold Prelim.zlength, ZIface.zlength in *.
(** step the machine before the model's first action *)
Ltac to_evt := match goal with |- implM _ ?C ?s ?Q _ => refine (implM_evt psegs C s Q (fun ms => implM psegs C s Q ms) _ _ (fun ms' H => H)) end.
Lemma zl_eq : forall {A} (l : list A), ZIface.zlength l = Prelim.zlength l.
Proof. reflexivity. Qed.

(** inflate_hm's totals: every return adds the call's output to total_out (inf_leave_h stores the totals before
    updatewindow, so a denied window grant does too; the early returns write nothing). In CAR_INFLATE's shape; a named
    hypothesis, model side (                               ) *)
Definition TOT_INFLATE : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s ->
    zs_total_out (zr_strm (snd (fst x))) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output (snd (fst x)))).

(** a D-state's blocks and counter set twice: the second setting wins *)
Lemma sd_frame : forall (d : DS) bs n bs' n', sd_alloc_n (sd_blocks (sd_alloc_n (sd_blocks d bs) n) bs') n' = sd_alloc_n (sd_blocks d bs') n'.
Proof. intros. destruct d; reflexivity. Qed.

(** a call's fresh ids keep the D-state's table ids_ok when the counter moves past them *)
Lemma ids_ok_grant : forall (nb bl : list (N * (bptr * Z))) (n n' : Z),
  ids_ok bl n -> n <= n' -> (forall b, In b (map fst nb) -> n <= Z.of_N b < n') -> List.NoDup (map fst nb) ->
  ids_ok (nb ++ bl) n'.
Proof.
  intros nb bl n n' (F & ND) LE NEW NDN. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros [b v] Hb. cbn [fst]. apply (in_map fst) in Hb. cbn in Hb. pose proof (NEW b Hb). lia.
    + eapply Forall_impl; [| exact F]. intros [b v] H. cbn in *. lia.
  - rewrite map_app. apply NoDup_app; [exact NDN| exact ND|].
    intros b Hb Hb'. pose proof (NEW b Hb) as X. rewrite Forall_forall in F.
    apply in_map_iff in Hb' as ([b' v] & E & Hin). cbn in E. subst b'. pose proof (F _ Hin) as Y. cbn in Y. lia.
Qed.

Section U2.
  Context {rc : runConstT}.
  (** the inflate contract at the zc hook instance (no header record: head 0) and the two model lemmas *)
  (*                     (       C3): DINF is the hp = 0 instance; uncompress2's stream never gets a gz_header *)
  Hypothesis DINF : ZiStmtHk0P.inflate_stmtP_h0 ZiStmtHkP.HI_ZC.
  Hypothesis STUCK : ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : ZcU2StepU.CAR_INFLATE.
  Hypothesis UIINF : ZcU2StepU.UI_INFLATE.   (* INFL_CONSUMED: 0 <= zr_consumed from the model, the state never primed *)
  Hypothesis TOTI : TOT_INFLATE.
  (** what the model does after the loop (uniform runs) *)
  Variable B : Type.
  Variable REST : zhooks zghost -> u2st -> SM zghost B.
  Hypothesis RU : forall t sc cf x i, ZcU2LogU.unif t sc cf (REST (hooksD req_zc G0) x) i.

  Variables (inb : list Z) (src dst dlen dlc slc s2v cap : Z) (LB : list block) (lo SP sp0 ab : Z) (m0 : mem)
            (t0 sc0 : Z) (cf0 : list Z) (st0 : PState) (b0 : N) (gp tp : word)
            (cs4 cs3 cs2 cs1 cs0 cra : word).
  (** the D-state outside its blocks and counter: the caller's, unchanged by the loop *)
  Variable dI : DS.
  Hypothesis H_SP : SP + 160 = sp0.
  Hypothesis H_ATL : ATOP <= lo.
  (* zlib 1.4: 32720 = ZC_STACK_P - 48, the frame of the larger of the two wrappers over uncompress2_z *)
  Hypothesis H_LO : lo + 32720 <= sp0.
  Hypothesis H_AL : SP mod 16 = 0.
  Hypothesis H_AB : sp0 <= ab.
  Hypothesis H_AB47 : ab <= 2^47.
  Hypothesis H_TP : tp = Z_to_bv 64 RATP.
  Hypothesis H_T0 : 0 <= t0 /\ t0 + 5 < 2^31.
  Hypothesis H_SC : 0 <= sc0 < 2^32.
  Hypothesis H_CF : Forall (fun b => 0 <= b < 256) cf0.
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : zlength inb + 4 < 2^31.
  Hypothesis H_SRC : 0 < src - 4.
  (* The disjunctive premises are hidden (ZcC2MainP.hide): every lia of the Section would case-split on them.
     [unhide] opens one where it is used. *)
  (* the source from its 4 pad bytes (ZcStmtDP r3): the caller's, outside the frame and the image *)
  Hypothesis H_RSRC : rclient_range LB sp0 (src - 4) (zlength inb + 4).
  Hypothesis H_SRCSIDE : ZcC2MainP.hide (sp0 <= src - 4 \/ src + zlength inb <= lo).
  Hypothesis H_SRCIMG : ZcC2MainP.hide (src + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= src - 4).
  (* the output: the caller's dest (zlib 1.4: also when *destLen = 0; 1.3.1 then used the byte at sp + 7) *)
  Hypothesis H_OUT : ZcC2MainP.hide (s2v = dst /\ cap = dlen).
  Hypothesis H_DL : 0 <= dlen < 2^31.
  Hypothesis H_DST : 0 < dst.
  Hypothesis H_RDST : rclient_range LB sp0 dst dlen.
  Hypothesis H_DSTSIDE : ZcC2MainP.hide (sp0 <= dst \/ dst + dlen <= lo).
  Hypothesis H_DSTIMG : ZcC2MainP.hide (dst + dlen <= AddrP.img_lo \/ AddrP.img_hi <= dst).
  Hypothesis H_DSTAB : dst + dlen <= ab.
  Hypothesis H_SRCAB : src + zlength inb <= ab.   (* INFL_IN_AB: uncompress2's new premise, from ZcU2Main *)
  Hypothesis H_AP1 : ZcC2MainP.hide (src + zlength inb <= dst \/ dst + dlen <= src - 4).
  (* the two length cells: the caller's, outside the frame, the image, the dest and the pad *)
  Hypothesis H_RDLC : rclient_range LB sp0 dlc 8.
  Hypothesis H_RSLC : rclient_range LB sp0 slc 8.
  Hypothesis H_DLCSIDE : ZcC2MainP.hide (sp0 <= dlc \/ dlc + 8 <= lo).
  Hypothesis H_SLCSIDE : ZcC2MainP.hide (sp0 <= slc \/ slc + 8 <= lo).
  Hypothesis H_DLCIMG : ZcC2MainP.hide (dlc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= dlc).
  Hypothesis H_SLCIMG : ZcC2MainP.hide (slc + 8 <= AddrP.img_lo \/ AddrP.img_hi <= slc).
  Hypothesis H_AP2 : ZcC2MainP.hide (dlc + 8 <= dst \/ dst + dlen <= dlc).
  Hypothesis H_AP4 : ZcC2MainP.hide (slc + 8 <= dst \/ dst + dlen <= slc).
  Hypothesis H_AP3 : ZcC2MainP.hide (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc).
  Hypothesis H_AP5 : ZcC2MainP.hide (slc + 8 <= src \/ src + zlength inb <= slc).

  (** ** The invariants at a loop point: unit-d's ZcU2StepU (6a325e75), at this Section's arguments *)
  #[local] Notation u2_bk := (ZcU2StepU.u2_bk inb cap).
  #[local] Notation u2_prime := ZcU2StepU.u2_prime.
  #[local] Notation u2_mdl := (ZcU2StepU.u2_mdl b0).
  #[local] Notation u2_tk := (ZcU2StepU.u2_tk t0).
  #[local] Notation u2_out := ZcU2StepU.u2_out.
  #[local] Notation u2M := ZcU2StepU.u2M.
  (** the memory and the D-state; [ai] / [ao] are the cursor cells' avail values *)
  Definition u2_mem (x : u2st) (ai ao : Z) (d : DS) (st : PState) (LBL : list block) (errv : word) (m : mem) : Prop :=
    ZiRepP.srep_inf_h ZRepP.HK_ZC m (bmap (d_blocks d) LBL) HA0 (SP) (u2_z x) (u2_s x)
    /\ zi_cursors m (SP) (src + u2_in_pos x) ai (s2v + zlength (u2_out x)) ao
    /\ rw_cells psegs m s2v [CB (length (u2_out x)) (to_bytes (u2_out x))]
    /\ (exists junk, rw_cells psegs m (s2v + zlength (u2_out x)) [CB (Z.to_nat (cap - zlength (u2_out x))) junk])
    /\ mem_inv psegs m /\ stk psegs m lo SP /\ DP.Tr2.ArmStmtP.prelro_cells0 m
    /\ bytes_at psegs m src (to_bytes inb) /\ bytes_at psegs m (src - 4) (to_bytes [0; 0; 0; 0])
    /\ rw_cells psegs m (SP + 112) [C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]
    /\ rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)] /\ rw_cells psegs m slc [C8 (Z_to_bv 64 (zlength inb))]
    /\ RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab
    /\ ids_ok (d_blocks d) (d_alloc_n d) /\ d_sched32 d = sc0 /\ d_cfg d = cf0
    /\ sd_alloc_n (sd_blocks d (d_blocks dI)) (d_alloc_n dI) = dI /\ ps_so st = ps_so st0
    /\ zs_total_out (u2_z x) = zlength (u2_out x) /\ Permutation (map fst (d_blocks d)) (inf_blks (u2_s x))
    /\ rpres LB sp0 (ZcStmtDP.zcX dst dlen dlc slc) m0 m.

  (** ** Arithmetic *)
  Lemma u2_cap : 0 <= cap < 2^31 /\ s2v + cap <= ab.
  Proof.
    pose proof H_SP as A1. pose proof H_AB as A2. pose proof H_DL as A3. pose proof H_DSTAB as A4. unhide H_OUT HO.
    clear - A1 A2 A3 A4 HO. destruct HO as (-> & ->); lia.
  Qed.

  (** the refills and the model step: ZcU2StepU's, at this Section's arguments *)
  Definition u2_refill := ZcU2StepU.u2_refill inb cap t0 H_INL (proj1 u2_cap) H_T0.
  Definition u2_ao_z := ZcU2StepU.u2_ao_z inb cap t0 H_INL (proj1 u2_cap) H_T0.
  Definition u2_ai_z := ZcU2StepU.u2_ai_z inb cap t0 H_INL (proj1 u2_cap) H_T0.
  Definition u2_step := ZcU2StepU.u2_step STUCK CARI UIINF inb cap t0 b0 H_INB H_INL (proj1 u2_cap) H_T0.

  (** ** Frames *)
  (** the refills store into the stream's two avail cells only; everything else of a loop point is kept *)
  Lemma u2_mem_refill : forall (x : u2st) (ai ao ai' ao' : Z) (d : DS) st LBL errv (m m' : mem),
    u2_bk x -> u2_mem x ai ao d st LBL errv m -> munch [(SP + 8, SP + 12); (SP + 32, SP + 36)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo SP ->
    rw_cells psegs m' (SP + 8) [C4 (Z_to_bv 64 ai')] -> rw_cells psegs m' (SP + 32) [C4 (Z_to_bv 64 ao')] ->
    u2_mem x ai' ao' d st LBL errv m'.
  Proof.
    intros x ai ao ai' ao' d st LBL errv m m' BK MM MU WM MI' ST' AI' AO'.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & PAD & FRR & DLC & SLC & HP & LR & AEF
                    & ERR & AUX & IDS & DSC & DCF & DFR & SO & TOT & PBL & PR).
    pose proof (@ATOP_lo rc) as AL. pose proof u2_cap as (CP & CAB).
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 32560 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { clear - AL H_ATL H_LO H_SP H_AB H_AB47. lia. }
    assert (ZO : 0 <= zlength (u2_out x)) by (clear; unfold zlength; lia).
    assert (ZOL : zlength (u2_out x) <= cap) by (clear - B5 B6 B7; zl; lia).
    destruct CUR as (CNI & CAI & CNO & CAO).
    replace (SP + 8) with (SP + AddrP.o_z_stream__avail_in) in AI' by ring.
    replace (SP + 32) with (SP + AddrP.o_z_stream__avail_out) in AO' by ring.
    assert (DJ : forall A n, (sp0 <= A \/ A + n <= lo) -> disjoint_from [(SP + 8, SP + 12); (SP + 32, SP + 36)] A n).
    { intros A n H. cbn [disjoint_from]. clear - H SPB. repeat split; lia. }
    assert (DJO : forall k n, 0 <= k -> k + n <= cap -> disjoint_from [(SP + 8, SP + 12); (SP + 32, SP + 36)] (s2v + k) n).
    { intros k n K0 KN. unhide H_OUT HO. unhide H_DSTSIDE DSS. destruct HO as (-> & ->).
      apply DJ. clear - DSS K0 KN. lia. }
    assert (CNI' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_in) [C8 (Z_to_bv 64 (src + u2_in_pos x))]).
    { eapply rw_cells_transport; [exact CNI| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. repeat split; lia. }
    assert (CNO' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_out) [C8 (Z_to_bv 64 (s2v + zlength (u2_out x)))]).
    { eapply rw_cells_transport; [exact CNO| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. repeat split; lia. }
    assert (SR' : ZiRepP.srep_inf_h ZRepP.HK_ZC m' (bmap (d_blocks d) LBL) HA0 (SP) (u2_z x) (u2_s x)).
    { apply (ZiLawsHkP.curi_hkP ZRepP.HK_ZC m m' (bmap (d_blocks d) LBL) HA0 (SP) (u2_z x) (u2_s x) ltac:(cbv; discriminate) SR).
      - intros a HA. apply MU.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 8 <= a < SP + 12) /\ ~ (SP + 32 <= a < SP + 36)).
        { destruct HA as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold fp_strm in HS. unfold ZRepLawsP.cur_ivlP in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - pose proof (bmap_In _ _ _ _ Hb) as IX. assert (IX' : In blk (LB ++ LBL)) by (apply in_or_app; right; exact IX).
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX') as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 (src + u2_in_pos x)), (Z_to_bv 64 ai'), (Z_to_bv 64 (s2v + zlength (u2_out x))), (Z_to_bv 64 ao').
        unfold ZRepLawsP.zs_curwP. split; [exact CNI'|]. split; [exact AI'|]. split; [exact CNO'| exact AO']. }
    assert (OPRE' : rw_cells psegs m' s2v [CB (length (u2_out x)) (to_bytes (u2_out x))]).
    { eapply rw_cells_transport; [exact OPRE| exact MU| exact WM|]. cbn [cells_size csize].
      replace s2v with (s2v + 0) by ring. apply DJO; [lia|]. unfold zlength in ZOL. lia. }
    assert (OROOM' : rw_cells psegs m' (s2v + zlength (u2_out x)) [CB (Z.to_nat (cap - zlength (u2_out x))) junk]).
    { eapply rw_cells_transport; [exact OROOM| exact MU| exact WM|]. cbn [cells_size csize]. apply DJO; lia. }
    unhide H_SRCSIDE SS. unhide H_DLCSIDE DLS. unhide H_SLCSIDE SLS.
    assert (LI : 0 <= zlength inb) by (clear; unfold zlength; lia).
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { eapply bytes_at_transport; [exact INB| exact MU|]. apply DJ. unfold to_bytes. rewrite length_map.
      unfold zlength in SS. clear - SS. lia. }
    assert (PAD' : bytes_at psegs m' (src - 4) (to_bytes [0; 0; 0; 0])).
    { eapply bytes_at_transport; [exact PAD| exact MU|]. apply DJ. cbn. clear - SS LI. lia. }
    assert (FRR' : rw_cells psegs m' (SP + 112) [C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
    { eapply rw_cells_transport; [exact FRR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. repeat split; lia. }
    assert (UR' : DP.Tr2.ArmStmtP.prelro_cells0 m').
    { eapply ZcC2LoopP.urelro_frame_out; [exact UR| exact MU|]. unfold ZcC2LoopP.wout. fa2; cbn [fst snd]; right; clear - SPB; lia. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 dlen)]).
    { eapply rw_cells_transport; [exact DLC| exact MU| exact WM|]. apply DJ. cbn. clear - DLS. lia. }
    assert (SLC' : rw_cells psegs m' slc [C8 (Z_to_bv 64 (zlength inb))]).
    { eapply rw_cells_transport; [exact SLC| exact MU| exact WM|]. apply DJ. cbn. clear - SLS. lia. }
    clear SS DLS SLS.
    assert (WF : Forall (rclient_write_ok (LB ++ LBL)) [(SP + 8, SP + 12); (SP + 32, SP + 36)]).
    { unfold rclient_write_ok. fa2; cbn [fst snd]; left; clear - SPB; lia. }
    assert (HP' : RHEAP st (LB ++ LBL) m') by (eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| exact WF]).
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
      fa2; cbn [fst snd]; clear - SPB; (split; [lia| right; lia]). }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { eapply ZcC2LoopP.aef_cells_frame_out; [exact AEF| exact MU| exact WM|].
      unfold ZcC2LoopP.wout. fa2; cbn [fst snd]; right; clear - SPB; lia. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize]. unfold RERRNO.
      repeat split; clear - SPB; lia. }
    assert (PR' : rpres LB sp0 (ZcStmtDP.zcX dst dlen dlc slc) m0 m').
    { assert (R0 : rpres (LB ++ LBL) sp0 (fun _ => False) m m').
      { apply (rpres_of_munch st (LB ++ LBL) sp0 lo (fun _ => False) _ m m' HP MU WM); [| exact H_ATL| clear - SPB; lia].
        fa2; cbn [fst snd]; right; clear - SPB; lia. }
      eapply rpres_trans; [exact PR|].
      eapply rpres_weaken; [exact R0| apply Z.le_refl| intros b Hb; apply in_or_app; left; exact Hb| intros a []]. }
    unfold u2_mem. split; [exact SR'|].
    split; [unfold zi_cursors; split; [exact CNI'|]; split; [exact AI'|]; split; [exact CNO'| exact AO']|].
    split; [exact OPRE'|]. split; [exists junk; exact OROOM'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact UR'|]. split; [exact INB'|]. split; [exact PAD'|].
    split; [exact FRR'|].
    split; [exact DLC'|]. split; [exact SLC'|]. split; [exact HP'|]. split; [exact LR|]. split; [exact AEF'|].
    split; [exact ERR'|]. split; [exact AUX'|]. split; [exact IDS|]. split; [exact DSC|]. split; [exact DCF|].
    split; [exact DFR|].
    split; [exact SO|]. split; [exact TOT|]. split; [exact PBL| exact PR'].
  Qed.

  (** ** Where things lie *)
  Lemma u2_spb : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 32560 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47.
  Proof. pose proof (@ATOP_lo rc) as AL. clear - AL H_ATL H_LO H_SP H_AB H_AB47. lia. Qed.

  (** a client byte of the caller at sp0: above the frame or below lo, and outside the library's blocks *)
  Lemma u2_client_where : forall st LBL (m : mem) A n a, RHEAP st (LB ++ LBL) m -> rclient_range LB sp0 A n ->
    A <= a < A + n -> (a + 1 <= lo \/ sp0 <= a) /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
  Proof.
    intros st LBL m A n a HP R Ha. pose proof u2_spb as SPB.
    assert (BR : forall b, In b (LB ++ LBL) -> rblock_range (blk_addr b) (blk_size b))
      by (intros b Hb; exact (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb)).
    pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    destruct R as [R|[(R1 & R2 & _)|(b & Hb & R1 & R2)]].
    - split; [right; clear - R Ha; lia|]. intros blk Hblk Hin.
      pose proof (BR blk (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & B4 & _). clear - R Ha Hin B4 SPB. lia.
    - split; [left; clear - R1 R2 Ha SPB; lia|]. intros blk Hblk Hin.
      pose proof (BR blk (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & _ & B5). clear - R1 R2 Ha Hin B5. lia.
    - pose proof (BR b (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & B4 & _).
      split; [left; clear - R1 R2 Ha B4 SPB; lia|]. intros blk Hblk Hin.
      assert (NE : blk_id b <> blk_id blk).
      { intros E.
        pose proof (ZcC2LoopP.nodup_map_eq blk_id (LB ++ LBL) b blk ND (in_or_app _ _ _ (or_introl Hb))
                      (in_or_app _ _ _ (or_intror Hblk)) E) as EQ.
        subst b. rewrite map_app in ND. exact (ZcC2MainP.nodup_app_both _ _ _ ND (in_map _ _ _ Hb) (in_map _ _ _ Hblk)). }
      pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))
                    (in_or_app _ _ _ (or_intror Hblk)) NE) as DJ.
      clear - R1 R2 Ha Hin DJ. lia.
  Qed.

  (** zlib 1.4 (      ): the END of a client range of the caller, possibly an empty one (1.4 runs inflate with no
      room when *destLen = 0, so the room's end must be placed too): not strictly inside a library block *)
  Lemma u2_client_end : forall st LBL (m : mem) A n, RHEAP st (LB ++ LBL) m -> rclient_range LB sp0 A n -> 0 <= n ->
    forall blk, In blk LBL -> ~ (blk_addr blk < A + n < blk_addr blk + blk_size blk).
  Proof.
    intros st LBL m A n HP R N0 blk Hblk Hin. pose proof u2_spb as SPB.
    assert (BR : forall b, In b (LB ++ LBL) -> rblock_range (blk_addr b) (blk_size b))
      by (intros b Hb; exact (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb)).
    pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    pose proof (BR blk (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & B4 & B5).
    destruct R as [R|[(R1 & R2 & _)|(b & Hb & R1 & R2)]].
    - clear - R N0 Hin B4 SPB. lia.
    - clear - R1 R2 N0 Hin B5. lia.
    - assert (NE : blk_id b <> blk_id blk).
      { intros E.
        pose proof (ZcC2LoopP.nodup_map_eq blk_id (LB ++ LBL) b blk ND (in_or_app _ _ _ (or_introl Hb))
                      (in_or_app _ _ _ (or_intror Hblk)) E) as EQ.
        subst b. rewrite map_app in ND. exact (ZcC2MainP.nodup_app_both _ _ _ ND (in_map _ _ _ Hb) (in_map _ _ _ Hblk)). }
      pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))
                    (in_or_app _ _ _ (or_intror Hblk)) NE) as DJ.
      clear - R1 R2 N0 Hin DJ. lia.
  Qed.

  (** what one inflate call may write, at a byte that is none of its parts *)
  Lemma u2_notX : forall LBL (d : DS) ist outp ocap hd a,
    ~ (SP <= a < SP + 112) -> (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
    ~ (outp <= a < outp + ocap) -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
    ~ ZiStmtHkP.zi2X_h (fun _ _ _ _ => False) ZiStmtHkP.HI_ZC (bmap (d_blocks d) LBL) HA0 (SP) ist outp ocap 0 hd a.
  Proof.
    intros LBL d ist outp ocap hd a NS NB NO NT [HS|[HB|[HO|[HH|HX]]]].
    - unfold fp_strm in HS.
      match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
      apply NS. clear - HS. lia.
    - destruct HB as (b & blk & _ & Hb & Hr). exact (NB blk (bmap_In _ _ _ _ Hb) Hr).
    - exact (NO HO).
    - destruct HH as [H0 _]. exact (H0 eq_refl).
    - cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC] in HX. unfold ZiStmtHkP.zc_X in HX. exact (NT HX).
  Qed.

  (** the room (zlib 1.4: always the caller's dest): off the frame's stream and saves, the library's blocks, the
      source with its pad, the tick and the length cells; its bytes are in the caller's write set *)
  Lemma u2_out_where : forall st LBL (m : mem) a, RHEAP st (LB ++ LBL) m -> s2v <= a < s2v + cap ->
    ~ (SP <= a < SP + 112) /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
    /\ ~ (src - 4 <= a < src + zlength inb) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)
    /\ ~ (SP + 112 <= a < sp0)
    /\ ~ (dlc <= a < dlc + 8) /\ ~ (slc <= a < slc + 8)
    /\ (rclient_addr LB sp0 a -> ZcStmtDP.zcX dst dlen dlc slc a).
  Proof.
    intros st LBL m a HP Ha. pose proof u2_spb as SPB. unhide H_OUT HO.
    destruct HO as (-> & ->).
    destruct (u2_client_where st LBL m dst dlen a HP H_RDST Ha) as [WH NB].
    unhide H_AP1 A1. unhide H_DSTIMG DI. unhide H_AP2 A2. unhide H_AP4 A4.
    split; [clear - WH SPB; lia|]. split; [exact NB|]. split; [clear - A1 Ha; lia|].
    split; [unfold PAEF_BLOCK; clear - DI Ha; lia|]. split; [clear - WH SPB; lia|].
    split; [clear - A2 Ha; lia|]. split; [clear - A4 Ha; lia|].
    intros _. unfold ZcStmtDP.zcX. left. exact Ha.
  Qed.

  (** the same for one client address *)
  Lemma u2_addr_where : forall st LBL (m : mem) a, RHEAP st (LB ++ LBL) m -> rclient_addr LB sp0 a ->
    (a + 1 <= lo \/ sp0 <= a) /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)).
  Proof.
    intros st LBL m a HP C. unfold rclient_addr, in_block in C.
    destruct C as [C|[(C1 & _)|(b & Hb & C1)]].
    - apply (u2_client_where st LBL m a 1 a HP); [left; exact C| clear; lia].
    - pose proof u2_spb as SPB. split; [left; clear - C1 SPB; lia|]. intros blk Hblk Hin.
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & _ & B5).
      clear - C1 Hin B5. lia.
    - apply (u2_client_where st LBL m a 1 a HP); [right; right; exists b; split; [exact Hb| clear - C1; lia]| clear; lia].
  Qed.

  (** the relro range is none of a call's parts *)
  Lemma u2_relro_notX : forall st LBL (m : mem) (d : DS) ist outp ocap hd a, RHEAP st (LB ++ LBL) m ->
    (outp + ocap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> DP.RDriver_iface.PRELRO_LO <= a < DP.RDriver_iface.PRELRO_HI ->
    ~ ZiStmtHkP.zi2X_h (fun _ _ _ _ => False) ZiStmtHkP.HI_ZC (bmap (d_blocks d) LBL) HA0 (SP) ist outp ocap 0 hd a.
  Proof.
    intros st LBL m d ist outp ocap hd a HP OI Ha. pose proof u2_spb as SPB. unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha.
    apply u2_notX.
    - clear - Ha SPB. lia.
    - intros blk Hblk Hin.
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & _ & B5).
      clear - Ha Hin B5. lia.
    - clear - Ha OI. lia.
    - unfold PAEF_BLOCK. clear - Ha. lia.
  Qed.

  (** ** One pass's inflate call: from inflate's entry (the pass's refills done: the cursors hold [u2_ai] / [u2_ao]) to
      its return, under the loop's zliftD split at the call (ZcU2LiftU.u2_iter) *)
  Lemma u2_call : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (st : PState)
      (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) ->
    u2_mem x (ZcU2LiftU.u2_ai x) (ZcU2LiftU.u2_ao x) d st LBL errv m ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall a1 (d1 : DS) (st1 : PState) (errv1 : word) (m' : mem) (F' : bvmap 5 word) (fc' : bv 32)
            (q0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       u2_bk (ZcU2LiftU.u2_next x (fst a1)) -> u2_mdl (ZcU2LiftU.u2_next x (fst a1)) ->
       d_alloc_n d <= d_alloc_n d1 <= t0 + 2 ->
       (u2_err (ZcU2LiftU.u2_next x (fst a1)) = Z_OK ->
          u2_tk (ZcU2LiftU.u2_next x (fst a1)) (d_alloc_n d1) /\ u2_prime (ZcU2LiftU.u2_next x (fst a1))
          /\ u2M (ZcU2LiftU.u2_next x (fst a1)) < u2M x) ->
       (exists LBL1, u2_mem (ZcU2LiftU.u2_next x (fst a1)) (u2_avail_in (ZcU2LiftU.u2_next x (fst a1)))
                       (u2_avail_out (ZcU2LiftU.u2_next x (fst a1))) d1 st1 LBL1 errv1 m') ->
       frm0 fc' -> -2^31 <= u2_err (ZcU2LiftU.u2_next x (fst a1)) < 2^31 ->
       implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m2 B REST inb n x a1) d1) st1 Q
         (MS (mkR ra (Z_to_bv 64 SP) gp tp q0' t1' t2' s0 s1 (Z_to_bv 64 (u2_err (ZcU2LiftU.u2_next x (fst a1))))
                  a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 s0 s1 (Z_to_bv 64 (SP)) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros Q n x d st LBL errv m F fc ra q0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           NPOS BK PU MDL TK MM RAE FRM K.
    pose proof u2_spb as SPB. pose proof u2_cap as (CP & CAB).
    destruct (u2_refill x BK) as (AI & AO & LN & LF & AIR & AOR).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    rewrite ?zl_eq in AI, AO, B4, B7.
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & PAD & FRR & DLC & SLC & HP & LR & AEF
                    & ERR & AUX & IDS & DSC & DCF & DFR & SO & TOT & PBL & PR0).
    destruct MDL as (JS & CR & UIs). pose proof JS as (_ & _ & HD0 & _).
    pose proof TK as (TK1 & TK2).
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
    assert (ZO : 0 <= zlength (u2_out x)) by (clear; unfold zlength; lia).
    assert (ZOL : zlength (u2_out x) <= cap) by (clear - B5 B6 B7; lia).
    pose proof H_INL as IL. assert (LI : 0 <= zlength inb) by (clear; unfold zlength; lia).
    set (cin := zfirstn (ZcU2LiftU.u2_ai x) (zskipn (u2_in_pos x) inb)).
    assert (LCIN : zlength cin = ZcU2LiftU.u2_ai x).
    { subst cin. clear - AI B1 B4 B2 B3 LI. unfold zfirstn, zskipn, zlength in *. rewrite length_firstn, length_skipn. lia. }
    assert (CINB : cin = zskipn (u2_in_pos x) inb).
    { subst cin. unfold zfirstn, zskipn. apply firstn_all2. rewrite length_skipn. clear - AI B1 B4 B2 B3 LI.
      unfold zlength in *. lia. }
    assert (BIN : bytes_at psegs m (src + u2_in_pos x) (to_bytes cin)).
    { rewrite CINB. unfold zskipn, to_bytes. pose proof INB as X. unfold to_bytes in X.
      rewrite <- (firstn_skipn (Z.to_nat (u2_in_pos x)) inb), map_app in X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X].
      rewrite length_map, length_firstn in X.
      replace (src + u2_in_pos x) with (src + Z.of_nat (Nat.min (Z.to_nat (u2_in_pos x)) (length inb))); [exact X|].
      clear - B1 B2 B3 B4 LI. unfold zlength in *. lia. }
    assert (CBY : Forall (fun b => 0 <= b < 256) cin).
    { rewrite CINB. unfold zskipn. apply ZcC2LoopP.Forall_skipn_c2. exact H_INB. }
    assert (CLEN : zlength cin + 4 < 2^31) by (rewrite LCIN, AI; clear - IL B1; lia).
    (* ---- inflate's premises ---- *)
    assert (PRE : zi_hook_pre d st LB LBL m errv ra (Z_to_bv 64 SP) tp fc lo ab).
    { unfold zi_hook_pre. rewrite SPU. pose proof H_T0 as T0R.
      split; [exact HP|]. split; [exact LR|]. split; [exact AEF|]. split; [exact ERR|]. split; [exact AUX|].
      split; [exact MI|]. split; [exact ST|]. split; [exact H_ATL|]. split; [unfold ZI_STACK_P; clear - SPB; lia|].
      split; [clear - SPB; lia|]. split; [exact H_AB47|]. split; [exact H_AL|]. split; [exact H_TP|].
      split; [exact RAE|]. split; [exact FRM|]. split; [rewrite DSC; exact H_SC|]. split; [clear - TK1 T0R; lia|].
      split; [unfold ZI2_TICKS; clear - TK1 T0R; lia|]. split; [rewrite DCF; exact H_CF| exact IDS]. }
    assert (HAT : head_at HA0 (u2_s x) 0) by (unfold head_at; rewrite HD0; reflexivity).
    assert (HRP : 0 <> 0 -> True) by (intros _; exact I).
    assert (PV0 : 0 < SP) by (clear - SPB; lia).
    assert (PVIMG : SP + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= SP) by (right; clear - SPB; lia).
    assert (PVR : rclient_range LB (bv_unsigned (Z_to_bv 64 SP)) (SP) ZSTRM_SIZE') by (rewrite SPU; left; clear; lia).
    assert (PVAB : SP + ZSTRM_SIZE' <= ab) by (unfold ZSTRM_SIZE'; clear - SPB; lia).
    assert (CUR' : zi_cursors m (SP) (src + u2_in_pos x) (zlength cin) (s2v + zlength (u2_out x)) (ZcU2LiftU.u2_ao x))
      by (rewrite LCIN; exact CUR).
    (*        PAD_OBLIV (      ): the 4 bytes below src + pos are a slice of PAD's zeros and the source bytes *)
    assert (PUc : InflPadAt.pad_at psegs m (src + u2_in_pos x) cin (ZcU2LiftU.u2_ao x)).
    { apply (InflPadAt.pad_at_slice psegs m src inb cin (u2_in_pos x) (ZcU2LiftU.u2_ao x) PAD INB H_INB
               ltac:(clear - B1 B2 B3 B4 LI; unfold ZIface.zlength; try unfold Prelim.zlength in *; try unfold zlength in *; lia)).
      destruct PU as [P0|[(PA & PL)|(PO & PLF)]].
      - left. exact P0.
      - right; left. change (ZIface.zlength cin) with (zlength cin). rewrite LCIN, (u2_ai_z x BK PA), PL. clear; lia.
      - right; right. rewrite (u2_ao_z x BK PO), PLF. clear; lia. }
    assert (IIMG : src + u2_in_pos x + zlength cin <= AddrP.img_lo \/ AddrP.img_hi <= src + u2_in_pos x - 4).
    { rewrite LCIN, AI. unhide H_SRCIMG SI. clear - SI B1. lia. }
    assert (IRC : rclient_range LB (bv_unsigned (Z_to_bv 64 SP)) (src + u2_in_pos x - 4) (zlength cin + 4)).
    { rewrite SPU, LCIN, AI.
      pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ (u2_in_pos x) (zlength inb - u2_in_pos x + 4) H_RSRC B1
                    ltac:(clear - B1 B2 B3 B4; lia) ltac:(clear; lia)) as R.
      replace (src - 4 + u2_in_pos x) with (src + u2_in_pos x - 4) in R by ring.
      apply (ZcC2MainP.rcr_lower _ _ _ _ _ R). clear - SPB; lia. }
    assert (IAP : forall a, src + u2_in_pos x - 4 <= a < src + u2_in_pos x + zlength cin ->
                    ~ fp_strm (SP) a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks (u2_s x)) a).
    { intros a Ha. rewrite LCIN, AI in Ha.
      destruct (u2_client_where st LBL m (src - 4) (zlength inb + 4) a HP H_RSRC ltac:(clear - Ha B1; lia)) as [WH NB].
      split.
      - unfold fp_strm. intros HS.
        match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
        clear - HS WH SPB. lia.
      - intros (b & blk & _ & Hb & Hr). exact (NB blk (bmap_In _ _ _ _ Hb) Hr). }
    assert (OROOM' : rw_cells psegs m (s2v + zlength (u2_out x)) [CB (Z.to_nat (ZcU2LiftU.u2_ao x)) junk])
      by (rewrite AO; exact OROOM).
    assert (OCAP : 0 <= ZcU2LiftU.u2_ao x < 2^31) by (rewrite AO; clear - ZO ZOL CP; lia).
    (* INFL_OUT_AB (                   ): the output ends at or below ab, from u2_cap *)
    assert (OAB : s2v + zlength (u2_out x) + ZcU2LiftU.u2_ao x <= ab)
      by (rewrite AO; pose proof u2_cap as UC; clear - UC; lia).
    assert (OPOS : 0 < s2v + zlength (u2_out x)
                   /\ (s2v + zlength (u2_out x) + ZcU2LiftU.u2_ao x <= AddrP.img_lo \/ AddrP.img_hi <= s2v + zlength (u2_out x))).
    { rewrite AO. unhide H_OUT HO. destruct HO as (E1 & E2); rewrite E1, E2 in *.
      unhide H_DSTIMG DI. pose proof H_DST as DP. clear - DI DP ZO ZOL. split; lia. }
    assert (ORC : rclient_range (LB ++ LBL) (bv_unsigned (Z_to_bv 64 SP)) (s2v + zlength (u2_out x)) (ZcU2LiftU.u2_ao x)).
    { rewrite SPU, AO. unhide H_OUT HO. destruct HO as (E1 & E2); rewrite E1, E2 in *.
      pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ (zlength (u2_out x)) (dlen - zlength (u2_out x)) H_RDST ZO
                    ltac:(clear - ZOL; lia) ltac:(clear; lia)) as R.
      apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R). clear - SPB; lia. }
    assert (FLR : Z_NO_FLUSH <= Z_NO_FLUSH <= Z_TREES) by (cbv; split; discriminate).
    assert (OAP : forall a, s2v + zlength (u2_out x) <= a < s2v + zlength (u2_out x) + ZcU2LiftU.u2_ao x ->
                    ~ fp_strm (SP) a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks (u2_s x)) a
                    /\ ~ (src + u2_in_pos x - 4 <= a < src + u2_in_pos x + zlength cin)
                    /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA0 (is_head (u2_s x)) gz_header_zero a)
                    /\ ~ ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC a).
    { intros a Ha. rewrite AO in Ha. rewrite LCIN, AI.
      destruct (u2_out_where st LBL m a HP ltac:(clear - Ha ZO; lia)) as (NS & NB & NI & NT & _).
      split.
      { unfold fp_strm. intros HS.
        match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
        apply NS. clear - HS. lia. }
      split; [intros (b & blk & _ & Hb & Hr); exact (NB blk (bmap_In _ _ _ _ Hb) Hr)|].
      split; [clear - NI B1; lia|]. split; [intros C; exfalso; exact (C eq_refl)|].
      cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC]. unfold ZiStmtHkP.zc_X. exact NT. }
    (* ---- the call, and the loop's zliftD split at it ---- *)
    (* INFL_OUT_EMPTY (                   ; zlib 1.4,       ): with no room left the output pointer is the END of the
       caller's dest (dst + dlen; dlen may be 0 at 1.4, so the 1.3.1 argument through "the last output byte" is
       replaced by the placement of that end: u2_client_end, H_DSTSIDE, H_AP1) *)
    assert (OEMP : ZcU2LiftU.u2_ao x = 0 ->
              ~ (SP < s2v + zlength (u2_out x) < SP + ZSTRM_SIZE')
              /\ ~ (src + u2_in_pos x - 4 < s2v + zlength (u2_out x) < src + u2_in_pos x + zlength cin)
              /\ ~ (exists b blk, In b (inf_blks (u2_s x)) /\ bmap (d_blocks d) LBL b = Some blk
                                  /\ blk_addr blk < s2v + zlength (u2_out x) < blk_addr blk + blk_size blk)).
    { intros A0. rewrite AO in A0. rewrite LCIN, AI.
      assert (EO : s2v + zlength (u2_out x) = dst + dlen)
        by (unhide H_OUT HO; destruct HO as (E1 & E2); rewrite E1, E2 in *; clear - A0; lia).
      rewrite EO. unhide H_DSTSIDE DSS. unhide H_AP1 A1. pose proof H_DL as DLR0.
      split; [unfold ZSTRM_SIZE'; clear - DSS SPB DLR0; lia|].
      split; [clear - A1 B1 DLR0; lia|].
      intros (b & blk & _ & Hb & Hr).
      exact (u2_client_end st LBL m dst dlen HP H_RDST (proj1 DLR0) blk (bmap_In _ _ _ _ Hb) Hr). }
    (* INFL_IN_AB (                   ): the remaining input ends by src + zlength inb <= ab *)
    assert (IAB : src + u2_in_pos x + zlength cin <= ab) by (rewrite LCIN, AI; clear - H_SRCAB B1; lia).
    eapply (ZcU2LiftU.u2_iter psegs raw_malloc raw_free B REST RU inb n x d st _ Q _ NPOS).
    { exact (DINF d st LB LBL HA0 m ra (Z_to_bv 64 SP) gp tp q0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc lo ab (SP) Z_NO_FLUSH (src + u2_in_pos x) (s2v + zlength (u2_out x))
                  (ZcU2LiftU.u2_ao x) errv cin (u2_z x) (u2_s x) gz_header_zero junk PRE SR HAT HRP (fun X => False_ind _ (X HD0)) (fun X => False_ind _ (X HD0)) (fun X => False_ind _ (X HD0)) (fun X => False_ind _ (X HD0)) CR UR PV0 PVIMG PVR
                  PVAB CUR' BIN CBY CLEN PUc IIMG IRC IAB IAP OROOM' OCAP OPOS ORC OAB FLR OAP OEMP). }
    intros a1 g1 d1 stS ms1 E1 POST Et Es Ec.
    destruct a1 as [[ist' zr] hd']. cbv beta iota in POST.
    destruct POST as (q0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & errv' & nb & NL & fr & LBL' & -> & FRM' & RCR & ED & TKB & IDN & NDN & LRN & LRF & FRS & HP' & SO'
                      & AEF' & MI' & ST' & ERR' & AUX' & PR & (FR0 & PERM & SR' & CUR2 & (junk' & OUT2) & CONS & OLEN & _ & OBY)).
    subst fr. cbn [fold_right] in ED, LRF. cbv iota in FRS. subst LBL'.
    rewrite SPU in ST', PR.
    rewrite DSC, DCF in E1.
    rewrite LCIN in CONS. cbn [fst snd] in E1.
    destruct (u2_step x (d_alloc_n d) sc0 cf0 ((ist', zr), hd') g1 BK (conj JS (conj CR UIs)) TK (srep_zrngP _ _ _ _ _ _ _ SR)
                E1 (proj2 CONS) OLEN OBY) as (BK' & MDL' & TKB' & OKF).
    (* the totals (TOT_INFLATE) *)
    destruct (ZcU2StepU.u2_zcall inb cap t0 H_INB H_INL (proj1 u2_cap) H_T0 x BK (srep_zrngP _ _ _ _ _ _ _ SR))
      as (ZOK & ZB).
    pose proof (TOTI _ _ _ _ _ _ _ _ _ ZOK ZB E1 CR) as TOT1. cbn [fst snd zc_strm ZcU2LiftU.u2_zc] in TOT1.
    (* ---- the D-state after the call ---- *)
    assert (DB1 : d_blocks d1 = nb ++ d_blocks d) by (rewrite ED, ZcC2MainP.sda_blocks, ZcLift.d_blocks_sdb; reflexivity).
    assert (DSC1 : d_sched32 d1 = sc0) by (rewrite Es; exact DSC).
    assert (DCF1 : d_cfg d1 = cf0) by (rewrite Ec; exact DCF).
    (* ---- what the call keeps: the client bytes off its parts ---- *)
    set (outp := s2v + zlength (u2_out x)) in *.
    assert (KEEP : forall A k cs, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = k -> rclient_range (LB ++ LBL) SP A k ->
              (forall a, A <= a < A + k -> ~ (SP <= a < SP + 112)
                 /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
                 /\ ~ (outp <= a < outp + ZcU2LiftU.u2_ao x) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)) ->
              rw_cells psegs m' A cs).
    { intros A k cs C Ek R N. eapply rpres_rw_cells; [exact PR| exact C| rewrite Ek; exact R|].
      intros a Ha. rewrite Ek in Ha. destruct (N a Ha) as (N1 & N2 & N3 & N4). apply u2_notX; assumption. }
    assert (KEEPB : forall A bs, bytes_at psegs m A bs -> rclient_range (LB ++ LBL) SP A (Z.of_nat (length bs)) ->
              (forall a, A <= a < A + Z.of_nat (length bs) -> ~ (SP <= a < SP + 112)
                 /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
                 /\ ~ (outp <= a < outp + ZcU2LiftU.u2_ao x) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)) ->
              bytes_at psegs m' A bs).
    { intros A bs C R N. eapply rpres_bytes_at; [exact PR| exact C| exact R|].
      intros a Ha. destruct (N a Ha) as (N1 & N2 & N3 & N4). apply u2_notX; assumption. }
    (* a caller byte of the source, the pad or a length cell: off every part *)
    assert (CPART : forall A nn a, rclient_range LB sp0 A nn -> A <= a < A + nn ->
              (A + nn <= AddrP.img_lo \/ AddrP.img_hi <= A) -> (forall a', s2v <= a' < s2v + cap -> ~ (A <= a' < A + nn)) ->
              ~ (SP <= a < SP + 112) /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
              /\ ~ (outp <= a < outp + ZcU2LiftU.u2_ao x) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)).
    { intros A nn a R Ha IM NO. destruct (u2_client_where st LBL m A nn a HP R Ha) as [WH NB].
      split; [clear - WH SPB; lia|]. split; [exact NB|]. split.
      - intros Ho. apply (NO a); [| exact Ha]. unfold outp in Ho. rewrite AO in Ho. clear - Ho ZO. lia.
      - unfold PAEF_BLOCK. clear - IM Ha. lia. }
    (* a frame byte above SP: off every part *)
    assert (FPART : forall a, SP <= a < sp0 -> ~ (SP <= a < SP + 112) -> ~ (s2v <= a < s2v + cap) ->
              ~ (SP <= a < SP + 112) /\ (forall blk, In blk LBL -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk))
              /\ ~ (outp <= a < outp + ZcU2LiftU.u2_ao x) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)).
    { intros a Ha NS NO. split; [exact NS|]. split.
      - intros blk Hblk Hin.
        pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror Hblk))) as (_ & _ & _ & B4' & _).
        clear - Ha Hin B4' SPB. lia.
      - split; [intros Ho; apply NO; unfold outp in Ho; rewrite AO in Ho; clear - Ho ZO; lia|].
        unfold PAEF_BLOCK. clear - Ha SPB. lia. }
    assert (OUTC : forall a', s2v <= a' < s2v + cap -> ~ (src <= a' < src + zlength inb) /\ ~ (src - 4 <= a' < src - 4 + 4)
                              /\ ~ (dlc <= a' < dlc + 8) /\ ~ (slc <= a' < slc + 8)).
    { intros a' Ha'. destruct (u2_out_where st LBL m a' HP Ha') as (_ & _ & NI & _ & _ & ND & NL' & _).
      split; [clear - NI; lia|]. split; [clear - NI LI; lia|]. split; [exact ND| exact NL']. }
    unhide H_SRCIMG SI. unhide H_DLCIMG DI'. unhide H_SLCIMG LI'.
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { apply KEEPB; [exact INB| |].
      - unfold to_bytes. rewrite length_map.
        pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 4 (zlength inb) H_RSRC ltac:(clear; lia) LI ltac:(clear; lia)) as R.
        replace (src - 4 + 4) with src in R by ring. unfold zlength in R. apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R).
        clear - SPB; lia.
      - intros a Ha. unfold to_bytes in Ha. rewrite length_map in Ha.
        apply (CPART (src - 4) (zlength inb + 4) a H_RSRC); [unfold zlength in *; clear - Ha; lia| clear - SI; lia|].
        intros a' Ha' Hin. destruct (OUTC a' Ha') as (N1 & N2 & _). clear - N1 N2 Hin. lia. }
    assert (PAD' : bytes_at psegs m' (src - 4) (to_bytes [0; 0; 0; 0])).
    { apply KEEPB; [exact PAD| |].
      - cbn [to_bytes map length]. change (Z.of_nat 4) with 4.
        pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 0 4 H_RSRC ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - LI; lia)) as R.
        rewrite Z.add_0_r in R. apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R). clear - SPB; lia.
      - intros a Ha. cbn [to_bytes map length] in Ha. change (Z.of_nat 4) with 4 in Ha.
        apply (CPART (src - 4) (zlength inb + 4) a H_RSRC); [clear - Ha LI; lia| clear - SI; lia|].
        intros a' Ha' Hin. destruct (OUTC a' Ha') as (N1 & N2 & _). clear - N1 N2 Hin. lia. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 dlen)]).
    { apply (KEEP dlc 8); [exact DLC| reflexivity| apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ H_RDLC); clear - SPB; lia|].
      intros a Ha. apply (CPART dlc 8 a H_RDLC Ha DI'). intros a' Ha' Hin. destruct (OUTC a' Ha') as (_ & _ & N3 & _).
      exact (N3 Hin). }
    assert (SLC' : rw_cells psegs m' slc [C8 (Z_to_bv 64 (zlength inb))]).
    { apply (KEEP slc 8); [exact SLC| reflexivity| apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ H_RSLC); clear - SPB; lia|].
      intros a Ha. apply (CPART slc 8 a H_RSLC Ha LI'). intros a' Ha' Hin. destruct (OUTC a' Ha') as (_ & _ & _ & N4).
      exact (N4 Hin). }
    assert (FRR' : rw_cells psegs m' (SP + 112) [C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
    { apply (KEEP (SP + 112) 48); [exact FRR| reflexivity| left; clear; lia|].
      intros a Ha. apply FPART; [clear - Ha SPB; lia| clear - Ha; lia|].
      intros Ho. destruct (u2_out_where st LBL m a HP Ho) as (_ & _ & _ & _ & NF & _). apply NF. clear - Ha SPB. lia. }
    assert (OPRE' : rw_cells psegs m' s2v [CB (length (u2_out x)) (to_bytes (u2_out x))]).
    { apply (KEEP s2v (zlength (u2_out x))); [exact OPRE| cbn [cells_size csize]; unfold zlength; clear; lia| |].
      - unhide H_OUT HO. destruct HO as (E1' & E2'); rewrite E1'; rewrite E2' in ZOL.
        pose proof (ZcC2LoopP.rclient_range_sub _ _ _ _ 0 (zlength (u2_out x)) H_RDST ltac:(clear; lia) ZO ltac:(clear - ZOL; lia))
          as R. rewrite Z.add_0_r in R. apply (ZcC2MainP.rcr_weaken _ _ _ _ _ _ R). clear - SPB; lia.
      - intros a Ha. destruct (u2_out_where st LBL m a HP ltac:(clear - Ha ZOL; lia)) as (NS & NB & _ & NT & _).
        split; [exact NS|]. split; [exact NB|]. split; [unfold outp; clear - Ha; lia| exact NT]. }
    assert (UR' : DP.Tr2.ArmStmtP.prelro_cells0 m').
    { apply (ZcC2MainP.urelro_rpres (LB ++ LBL) SP _ m m' UR PR). intros a Ha.
      exact (u2_relro_notX st LBL m d (u2_s x) outp (ZcU2LiftU.u2_ao x) hd' a HP (proj2 OPOS) Ha). }
    (* ---- the output: the old bytes, then the call's ---- *)
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m' _ [_] [_])) in OUT2. destruct OUT2 as [O1 O2].
    cbn [cells_size csize] in O2.
    assert (OC : rw_cells psegs m' s2v [CB (length (u2_out x ++ zr_output zr)) (to_bytes (u2_out x ++ zr_output zr))]).
    { assert (OC2 : rw_cells psegs m' s2v ([CB (length (u2_out x)) (to_bytes (u2_out x))]
                                            ++ [CB (length (zr_output zr)) (to_bytes (zr_output zr))])).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m' s2v _ _)). split; [exact OPRE'|]. cbn [cells_size csize].
        replace (s2v + Z.of_nat (length (u2_out x) + 0)) with outp by (unfold outp, zlength; rewrite Nat.add_0_r; ring).
        exact O1. }
      pose proof (rw_cells_merge psegs m' s2v [] [CB (length (u2_out x)) (to_bytes (u2_out x));
                                                 CB (length (zr_output zr)) (to_bytes (zr_output zr))] [] OC2) as OM.
      cbn [app cells_size cells_bytes csize cbytes] in OM. rewrite Nat.add_0_r, app_nil_r in OM.
      unfold to_bytes in OM |- *. rewrite length_app, map_app. exact OM. }
    (* ---- the next loop point ---- *)
    assert (OUTY : u2_out (ZcU2LiftU.u2_next x (ist', zr)) = u2_out x ++ zr_output zr)
      by (rewrite ZcU2StepU.u2_out_next; reflexivity).
    assert (ZOY : zlength (zr_output zr) <= ZcU2LiftU.u2_ao x) by exact OLEN.
    assert (ZOY0 : 0 <= zlength (zr_output zr)) by (clear; unfold zlength; lia).
    assert (AIY : u2_avail_in (ZcU2LiftU.u2_next x (ist', zr)) = ZcU2LiftU.u2_ai x - zr_consumed zr).
    { cbn [ZcU2LiftU.u2_next u2_avail_in fst snd]. apply ZIface.wrap32_id. clear - CONS AIR. lia. }
    assert (AOY : u2_avail_out (ZcU2LiftU.u2_next x (ist', zr)) = ZcU2LiftU.u2_ao x - zlength (zr_output zr)).
    { cbn [ZcU2LiftU.u2_next u2_avail_out fst snd]. rewrite <- zl_eq. apply ZIface.wrap32_id. rewrite zl_eq.
      clear - ZOY ZOY0 AOR. lia. }
    refine (K ((ist', zr), hd') d1 stS errv' m' FR' fc' q0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
              BK' MDL' _ _ _ FRM' RCR).
    - rewrite Et. exact TKB'.
    - intros EOK. destruct (OKF EOK) as (TKn & PRn & Mn). rewrite Et. split; [exact TKn|]. split; [exact PRn| exact Mn].
    - exists (NL ++ LBL). cbn [fst].
      split; [exact SR'|].
      split.
      { rewrite AIY, AOY, OUTY. cbn [ZcU2LiftU.u2_next u2_in_pos fst snd]. unfold Prelim.zlength in *.
        rewrite length_app, Nat2Z.inj_add. rewrite LCIN in CUR2. unfold outp, Prelim.zlength in CUR2.
        rewrite !Z.add_assoc. exact CUR2. }
      split; [rewrite OUTY; exact OC|].
      split.
      { exists junk'. rewrite OUTY. rewrite AO in O2. unfold outp in O2.
        replace (s2v + zlength (u2_out x ++ zr_output zr))
          with (s2v + zlength (u2_out x) + Z.of_nat (length (zr_output zr) + 0)) by (unfold zlength; rewrite length_app, Nat.add_0_r; lia).
        replace (cap - zlength (u2_out x ++ zr_output zr)) with (cap - zlength (u2_out x) - zlength (zr_output zr))
          by (unfold zlength; rewrite length_app; lia).
        exact O2. }
      split; [exact MI'|]. split; [exact ST'|]. split; [exact UR'|]. split; [exact INB'|]. split; [exact PAD'|].
      split; [exact FRR'|]. split; [exact DLC'|]. split; [exact SLC'|].
      split; [exact HP'|]. split; [rewrite DB1; exact (lbl_rel_app _ _ _ _ LRN LR)|]. split; [exact AEF'|].
      split; [exact ERR'|]. split; [exact AUX'|].
      split; [rewrite DB1; exact (ids_ok_grant nb (d_blocks d) (d_alloc_n d) (d_alloc_n d1) IDS (proj1 TKB) IDN NDN)|].
      split; [exact DSC1|]. split; [exact DCF1|]. split; [rewrite ED, sd_frame; exact DFR|]. split; [rewrite SO'; exact SO|].
      split.
      { cbn [ZcU2LiftU.u2_next u2_z fst snd]. rewrite OUTY, TOT1, TOT. rewrite AO in ZOY.
        rewrite ZIface.wrap64_id by (clear - ZO ZOL ZOY ZOY0 CP; zl; lia).
        clear. zl. rewrite length_app. lia. }
      split.
      { cbn [ZcU2LiftU.u2_next u2_s fst]. rewrite DB1, map_app.
        exact (Permutation_trans (Permutation_app_head (map fst nb) PBL) PERM). }
      eapply rpres_trans; [exact PR0|].
      eapply ZcC2MainP.rpres_restrict.
      { eapply rpres_weaken; [exact PR| clear - SPB; lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa]. }
      intros a Ha HC Xa. destruct (u2_addr_where st LBL m a HP HC) as [WH NB].
      destruct Xa as [HS|[HB|[HO|[HH|HX]]]].
      + exfalso. unfold fp_strm in HS.
        match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
        clear - HS WH SPB. lia.
      + exfalso. destruct HB as (b & blk & _ & Hb & Hr). exact (NB blk (bmap_In _ _ _ _ Hb) Hr).
      + destruct (u2_out_where st LBL m a HP ltac:(unfold outp in HO; rewrite AO in HO; clear - HO ZO; lia))
          as (_ & _ & _ & _ & _ & _ & _ & XZ). exact (XZ HC).
      + exfalso. destruct HH as [H0 _]. exact (H0 eq_refl).
      + cbn [ZiStmtHkP.hi_X ZiStmtHkP.HI_ZC] in HX. unfold ZiStmtHkP.zc_X in HX. unfold ZcStmtDP.zcX. right; right; right. exact HX.
  Qed.

  (** ** The two call sites, the refills, one pass *)
  (** what follows a pass's call: the loop head (+0x120) for the next state on Z_OK, the exit (+0x12c, a0 = the code)
      otherwise *)
  Definition u2_K (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (a1 : (inflate_state * ZRet) * gz_header) (d1 : DS) (st1 : PState) (LBL1 : list block) (errv1 : word) (m' : mem) (F' : bvmap 5 word) (fc' : bv 32)
           (ra' q0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      u2_bk (ZcU2LiftU.u2_next x (fst a1)) -> u2_mdl (ZcU2LiftU.u2_next x (fst a1)) -> t0 + 1 <= d_alloc_n d1 <= t0 + 2 ->
      u2_mem (ZcU2LiftU.u2_next x (fst a1)) (u2_avail_in (ZcU2LiftU.u2_next x (fst a1)))
             (u2_avail_out (ZcU2LiftU.u2_next x (fst a1))) d1 st1 LBL1 errv1 m' ->
      frm0 fc' -> -2^31 <= u2_err (ZcU2LiftU.u2_next x (fst a1)) < 2^31 ->
      (u2_err (ZcU2LiftU.u2_next x (fst a1)) = Z_OK ->
         u2_tk (ZcU2LiftU.u2_next x (fst a1)) (d_alloc_n d1) -> u2_prime (ZcU2LiftU.u2_next x (fst a1)) ->
         u2M (ZcU2LiftU.u2_next x (fst a1)) < u2M x ->
         implM psegs (zliftD raw_malloc raw_free req_zc G0
                        (ZcU2LiftU.u2_m B REST inb (n - 1) (ZcU2LiftU.u2_next x (fst a1))) d1) st1 Q
           (MS (mkR ra' (Z_to_bv 64 SP) gp tp q0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0' a1' a2' a3' a4' a5' a6' a7'
                    (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x))
                    s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F' (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xfc))) fc' None m' (seg_rom psegs)))
      /\ (u2_err (ZcU2LiftU.u2_next x (fst a1)) <> Z_OK ->
         implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => REST hk (ZcU2LiftU.u2_next x (fst a1))) d1) st1 Q
           (MS (mkR ra' (Z_to_bv 64 SP) gp tp q0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 slc)
                    (Z_to_bv 64 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) a1' a2' a3' a4' a5' a6' a7'
                    (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x))
                    s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F' (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x108))) fc' None m' (seg_rom psegs))).

  (** the model after a pass's call: another trip on Z_OK, else what follows the loop *)
  Lemma u2_m2_ok : forall n x (a1 : (inflate_state * ZRet) * gz_header), u2_err (ZcU2LiftU.u2_next x (fst a1)) = Z_OK -> forall g,
    ZcU2LiftU.u2_m2 B REST inb n x a1 (hooksD req_zc G0) g
    = ZcU2LiftU.u2_m B REST inb (n - 1) (ZcU2LiftU.u2_next x (fst a1)) (hooksD req_zc G0) g.
  Proof. intros n x a1 E g. unfold ZcU2LiftU.u2_m2, ZcU2LiftU.u2_m. rewrite E. reflexivity. Qed.

  Lemma u2_m2_exit : forall n x (a1 : (inflate_state * ZRet) * gz_header), u2_err (ZcU2LiftU.u2_next x (fst a1)) <> Z_OK -> forall g,
    ZcU2LiftU.u2_m2 B REST inb n x a1 (hooksD req_zc G0) g = REST (hooksD req_zc G0) (ZcU2LiftU.u2_next x (fst a1)) g.
  Proof.
    intros n x a1 E g. unfold ZcU2LiftU.u2_m2. replace (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? Z_OK) with false
      by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  (** a call's return: the post facts in u2_K's shape *)
  Lemma u2_ret : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (rpc : Z) (s5 s6 s7 s8 s9 s10 s11 : word),
    u2_tk x (d_alloc_n d) -> u2_K Q n x s5 s6 s7 s8 s9 s10 s11 ->
    forall (a1 : (inflate_state * ZRet) * gz_header) (d1 : DS) (st1 : PState) (errv1 : word) (m' : mem) (F' : bvmap 5 word) (fc' : bv 32)
           (q0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      u2_bk (ZcU2LiftU.u2_next x (fst a1)) -> u2_mdl (ZcU2LiftU.u2_next x (fst a1)) ->
      d_alloc_n d <= d_alloc_n d1 <= t0 + 2 ->
      (u2_err (ZcU2LiftU.u2_next x (fst a1)) = Z_OK ->
         u2_tk (ZcU2LiftU.u2_next x (fst a1)) (d_alloc_n d1) /\ u2_prime (ZcU2LiftU.u2_next x (fst a1))
         /\ u2M (ZcU2LiftU.u2_next x (fst a1)) < u2M x) ->
      (exists LBL1, u2_mem (ZcU2LiftU.u2_next x (fst a1)) (u2_avail_in (ZcU2LiftU.u2_next x (fst a1)))
                      (u2_avail_out (ZcU2LiftU.u2_next x (fst a1))) d1 st1 LBL1 errv1 m') ->
      frm0 fc' -> -2^31 <= u2_err (ZcU2LiftU.u2_next x (fst a1)) < 2^31 ->
      (rpc = addr! (AddrP.f_uncompress2_z + 0xb4) \/ rpc = addr! (AddrP.f_uncompress2_z + 0xf8)) ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m2 B REST inb n x a1) d1) st1 Q
        (MS (mkR (Z_to_bv 64 rpc) (Z_to_bv 64 SP) gp tp q0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 slc)
                 (Z_to_bv 64 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) a1' a2' a3' a4' a5' a6' a7'
                 (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x))
                 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            F' (ret_pc (Z_to_bv 64 rpc)) fc' None m' (seg_rom psegs)).
  Proof.
    intros Q n x d rpc s5 s6 s7 s8 s9 s10 s11 TK KS a1 d1 st1 errv1 m' F' fc' q0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
           t3' t4' t5' t6' BK' MDL' TKB OKF (LBL1 & MM') FRM' RC RPC.
    assert (DB : t0 + 1 <= d_alloc_n d1 <= t0 + 2) by (destruct TK as [TK1 _]; clear - TK1 TKB; lia).
    destruct (KS a1 d1 st1 LBL1 errv1 m' F' fc' (Z_to_bv 64 rpc) q0' t1' t2'
                (Z_to_bv 64 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                BK' MDL' DB MM' FRM' RC) as [KOK KEX].
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    destruct (Z.eqb_spec (u2_err (ZcU2LiftU.u2_next x (fst a1))) Z_OK) as [E|E].
    - destruct (OKF E) as (TKn & PRn & Mn).
      apply (ZcU2LiftU.zliftD_ext psegs raw_malloc raw_free req_zc G0 _ _ d1 st1 Q _ (u2_m2_ok n x a1 E)).
      to_evt. destruct RPC as [-> | ->]; ret_pc_lits.
      + (* +0xd8: beqz a0, +0x120 *)
        zstep. rewrite (ZcC2LoopP.bv_eqb_lit0 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) by (clear - RC; lia).
        replace (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? 0) with true by (symmetry; apply Z.eqb_eq; exact E).
        cbv beta iota. apply evt_done. exact (KOK E TKn PRn Mn).
      + (* +0x11c: bnez a0, +0x12c *)
        zstep. rewrite (ZcC2LoopP.bv_eqb_lit0 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) by (clear - RC; lia).
        replace (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? 0) with true by (symmetry; apply Z.eqb_eq; exact E).
        cbv beta iota delta [negb]. apply evt_done. exact (KOK E TKn PRn Mn).
    - apply (ZcU2LiftU.zliftD_ext psegs raw_malloc raw_free req_zc G0 _ (fun hk => REST hk (ZcU2LiftU.u2_next x (fst a1))) d1 st1 Q _
                (u2_m2_exit n x a1 E)).
      to_evt. destruct RPC as [-> | ->]; ret_pc_lits.
      + (* +0xd8: beqz a0 (not taken) ; +0xdc: j +0x12c *)
        zstep. rewrite (ZcC2LoopP.bv_eqb_lit0 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) by (clear - RC; lia).
        replace (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
        cbv beta iota. zstep. apply evt_done. exact (KEX E).
      + (* +0x11c: bnez a0, +0x12c (taken) *)
        zstep. rewrite (ZcC2LoopP.bv_eqb_lit0 (u2_err (ZcU2LiftU.u2_next x (fst a1)))) by (clear - RC; lia).
        replace (u2_err (ZcU2LiftU.u2_next x (fst a1)) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
        cbv beta iota delta [negb]. apply evt_done. exact (KEX E).
  Qed.

  (** a call site: mv a0,sp ; li a1,0 ; jal inflate (site 1 at +0xcc, returning to +0xd8; site 2 at +0x110, returning
      to +0x11c), the refills done *)
  Lemma u2_site : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (st : PState)
      (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32) (spc : Z)
      (ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    (spc = addr! (AddrP.f_uncompress2_z + 0xa8) \/ spc = addr! (AddrP.f_uncompress2_z + 0xec)) ->
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) ->
    u2_mem x (ZcU2LiftU.u2_ai x) (ZcU2LiftU.u2_ao x) d st LBL errv m -> frm0 fc -> u2_K Q n x s5 s6 s7 s8 s9 s10 s11 ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x))
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 spc) fc None m (seg_rom psegs)).
  Proof.
    intros Q n x d st LBL errv m F fc spc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SPC NPOS BK PU MDL TK MM FRM KS.
    pose proof MM as (_ & _ & _ & _ & MI & _). pose proof u2_spb as SPB.
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
    to_evt.
    destruct SPC as [-> | ->].
    - (* mv a0,sp ; li a1,0 ; jal inflate *)
      zstep. zstep. zstep. apply evt_done. rewrite ?SPU.
      refine (u2_call Q n x d st LBL errv m F fc (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xb4))) q0 t1 t2 (Z_to_bv 64 dlc)
                (Z_to_bv 64 slc) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 NPOS BK PU MDL TK MM _ FRM _).
      { rewrite unsigned_lit by lia. reflexivity. }
      intros a1' d1 st1 errv1 m' F' fc' q0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' BK' MDL' TKB OKF MM' FRM' RC.
      exact (u2_ret Q n x d (addr! (AddrP.f_uncompress2_z + 0xb4)) s5 s6 s7 s8 s9 s10 s11 TK KS a1' d1 st1 errv1 m' F' fc'
               q0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' BK' MDL' TKB OKF MM' FRM' RC (or_introl eq_refl)).
    - zstep. zstep. zstep. apply evt_done. rewrite ?SPU.
      refine (u2_call Q n x d st LBL errv m F fc (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xf8))) q0 t1 t2 (Z_to_bv 64 dlc)
                (Z_to_bv 64 slc) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (ZcU2LiftU.u2_ln x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 NPOS BK PU MDL TK MM _ FRM _).
      { rewrite unsigned_lit by lia. reflexivity. }
      intros a1' d1 st1 errv1 m' F' fc' q0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' BK' MDL' TKB OKF MM' FRM' RC.
      exact (u2_ret Q n x d (addr! (AddrP.f_uncompress2_z + 0xf8)) s5 s6 s7 s8 s9 s10 s11 TK KS a1' d1 st1 errv1 m' F' fc'
               q0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' BK' MDL' TKB OKF MM' FRM' RC (or_intror eq_refl)).
  Qed.

  (** the input refill (+0xfc: avail_in = min(len, MAX) ; len -= it), then call site 2 *)
  Lemma u2_rin : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (st : PState)
      (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) -> u2_avail_in x = 0 ->
    u2_mem x (u2_avail_in x) (ZcU2LiftU.u2_ao x) d st LBL errv m -> frm0 fc -> u2_K Q n x s5 s6 s7 s8 s9 s10 s11 ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len x)) (Z_to_bv 64 (ZcU2LiftU.u2_lf x))
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xd8))) fc None m (seg_rom psegs)).
  Proof.
    intros Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           NPOS BK PU MDL TK AI0 MM FRM KS.
    pose proof u2_spb as SPB. pose proof BK as (B1 & B2 & B3 & B4 & _).
    destruct (u2_refill x BK) as (_ & _ & ELN & _).
    pose proof (u2_ai_z x BK AI0) as EAI.
    assert (LNR : 0 <= u2_len x < U2_MAX) by (pose proof H_INL as IL; unfold U2_MAX; clear - B1 B2 B3 B4 IL; zl; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    replace (SP + AddrP.o_z_stream__avail_in) with (SP + 8) in CAI by (clear; lia).
    replace (SP + AddrP.o_z_stream__avail_out) with (SP + 32) in CAO by (clear; lia).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    to_evt.
    (* mv a0,s4 ; bltu s4,s5,+0x108 *)
    zstep. zstep.
    rewrite (ZcC2LoopP.bv_ltu_lits (u2_len x) U2_MAX) by (unfold U2_MAX in *; clear - LNR; lia).
    replace (u2_len x <? U2_MAX) with true by (symmetry; apply Z.ltb_lt; clear - LNR; lia).
    cbv beta iota.
    (* sw a0,16(sp) ; sub s4,s4,a0 *)
    zstep. zstep.
    rewrite ?(ZcC2LoopP.land64_id (u2_len x)) by (unfold U2_MAX in LNR; clear - LNR; lia).
    replace (u2_len x + - u2_len x) with (ZcU2LiftU.u2_ln x) by (rewrite ELN; ring).
    rewrite <- EAI in CAI.
    pose proof (u2_mem_refill x _ _ (ZcU2LiftU.u2_ai x) (ZcU2LiftU.u2_ao x) d st LBL errv m _ BK MM MU WM MI ST CAI CAO) as MM1.
    apply evt_done.
    exact (u2_site Q n x d st LBL errv _ F fc (addr! (AddrP.f_uncompress2_z + 0xec)) ra q0 t1 t2 (Z_to_bv 64 (u2_len x))
             a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (or_intror eq_refl) NPOS BK PU MDL TK MM1 FRM KS).
  Qed.

  (** the output refill (+0xe0: avail_out = min(left, MAX) ; left -= it), then +0xf4's check of avail_in: call site 1,
      or the input refill *)
  Lemma u2_rout : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (st : PState)
      (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) -> u2_avail_out x = 0 ->
    u2_mem x (u2_avail_in x) (u2_avail_out x) d st LBL errv m -> frm0 fc -> u2_K Q n x s5 s6 s7 s8 s9 s10 s11 ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len x)) (Z_to_bv 64 (u2_left x))
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xbc))) fc None m (seg_rom psegs)).
  Proof.
    intros Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           NPOS BK PU MDL TK AO0 MM FRM KS.
    pose proof u2_spb as SPB. pose proof u2_cap as (CP & _).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    destruct (u2_refill x BK) as (_ & _ & _ & ELF & _).
    pose proof (u2_ao_z x BK AO0) as EAO.
    assert (ZO : 0 <= zlength (u2_out x)) by (clear; zl; lia).
    assert (LR : 0 <= u2_left x < U2_MAX) by (unfold U2_MAX; clear - B5 B6 B7 ZO CP; zl; lia).
    assert (AIR : 0 <= u2_avail_in x < 2^32) by (pose proof H_INL as IL; clear - B1 B2 B3 B4 IL; zl; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    replace (SP + AddrP.o_z_stream__avail_in) with (SP + 8) in CAI by (clear; lia).
    replace (SP + AddrP.o_z_stream__avail_out) with (SP + 32) in CAO by (clear; lia).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    to_evt.
    (* mv a0,s3 ; bltu s3,s5,+0xec *)
    zstep. zstep.
    rewrite (ZcC2LoopP.bv_ltu_lits (u2_left x) U2_MAX) by (unfold U2_MAX in *; clear - LR; lia).
    replace (u2_left x <? U2_MAX) with true by (symmetry; apply Z.ltb_lt; clear - LR; lia).
    cbv beta iota.
    (* sw a0,40(sp) ; sub s3,s3,a0 *)
    zstep. zstep.
    rewrite ?(ZcC2LoopP.land64_id (u2_left x)) by (unfold U2_MAX in LR; clear - LR; lia).
    replace (u2_left x + - u2_left x) with (ZcU2LiftU.u2_lf x) by (rewrite ELF; ring).
    rewrite <- EAO in CAO.
    pose proof (u2_mem_refill x _ _ (u2_avail_in x) (ZcU2LiftU.u2_ao x) d st LBL errv m _ BK MM MU WM MI ST CAI CAO) as MM1.
    (* lw a0,16(sp) ; bnez a0,+0xcc *)
    zstep. zstep.
    rewrite (ZcC2LoopP.sx32_eqb0 (u2_avail_in x)) by exact AIR.
    destruct (Z.eqb_spec (u2_avail_in x) 0) as [AI0|AIN].
    - cbv beta iota delta [negb]. apply evt_done.
      exact (u2_rin Q n x d st LBL errv _ F fc ra q0 t1 t2 (sx32 (Z_to_bv 64 (u2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 NPOS BK PU MDL TK AI0 MM1 FRM KS).
    - cbv beta iota delta [negb]. destruct (ZcU2StepU.u2_ai_nz x AIN) as (EAI & ELN). rewrite <- EAI in MM1. rewrite <- ELN.
      apply evt_done.
      exact (u2_site Q n x d st LBL errv _ F fc (addr! (AddrP.f_uncompress2_z + 0xa8)) ra q0 t1 t2
               (sx32 (Z_to_bv 64 (u2_avail_in x))) a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (or_introl eq_refl)
               NPOS BK PU MDL TK MM1 FRM KS).
  Qed.

  (** one pass from a loop point ([u2_pc]: the output refill when avail_out = 0; else +0xc4's check of avail_in) *)
  Lemma u2_pass : forall (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS) (st : PState)
      (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) ->
    u2_mem x (u2_avail_in x) (u2_avail_out x) d st LBL errv m -> frm0 fc -> u2_K Q n x s5 s6 s7 s8 s9 s10 s11 ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len x)) (Z_to_bv 64 (u2_left x))
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (u2_pc x)) fc None m (seg_rom psegs)).
  Proof.
    intros Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           NPOS BK PU MDL TK MM FRM KS.
    pose proof u2_spb as SPB. pose proof BK as (B1 & B2 & B3 & B4 & _).
    assert (AIR : 0 <= u2_avail_in x < 2^32) by (pose proof H_INL as IL; clear - B1 B2 B3 B4 IL; zl; lia).
    unfold u2_pc. destruct (Z.eqb_spec (u2_avail_out x) 0) as [AO0|AON].
    - exact (u2_rout Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               NPOS BK PU MDL TK AO0 MM FRM KS).
    - destruct (ZcU2StepU.u2_ao_nz x AON) as (EAO & ELF).
      pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
      replace (SP + AddrP.o_z_stream__avail_in) with (SP + 8) in CAI by (clear; lia).
      to_evt.
      (* +0xc4: lw a0,16(sp) ; beqz a0,+0xfc *)
      zstep. zstep.
      rewrite (ZcC2LoopP.sx32_eqb0 (u2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (u2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota. rewrite <- EAO in MM. rewrite <- ELF. apply evt_done.
        exact (u2_rin Q n x d st LBL errv m F fc ra q0 t1 t2 (sx32 (Z_to_bv 64 (u2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 NPOS BK PU MDL TK AI0 MM FRM KS).
      + cbv beta iota. destruct (ZcU2StepU.u2_ai_nz x AIN) as (EAI & ELN).
        rewrite <- EAO, <- EAI in MM. rewrite <- ELF, <- ELN. apply evt_done.
        exact (u2_site Q n x d st LBL errv m F fc (addr! (AddrP.f_uncompress2_z + 0xa8)) ra q0 t1 t2
                 (sx32 (Z_to_bv 64 (u2_avail_in x))) a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (or_introl eq_refl)
                 NPOS BK PU MDL TK MM FRM KS).
  Qed.

  (** the loop's exit (+0x12c, a0 = the code) for the final state *)
  Definition u2_X (Q : B * DS -> PState -> machine_state -> Prop) (s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (y : u2st) (d1 : DS) (st1 : PState) (LBL1 : list block) (errv1 : word) (m' : mem) (F' : bvmap 5 word) (fc' : bv 32)
           (ra' q0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      u2_bk y -> u2_mdl y -> t0 + 1 <= d_alloc_n d1 <= t0 + 2 -> u2_err y <> Z_OK -> -2^31 <= u2_err y < 2^31 ->
      u2_mem y (u2_avail_in y) (u2_avail_out y) d1 st1 LBL1 errv1 m' -> frm0 fc' ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0 (fun hk => REST hk y) d1) st1 Q
        (MS (mkR ra' (Z_to_bv 64 SP) gp tp q0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 slc) (Z_to_bv 64 (u2_err y))
                 a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len y)) (Z_to_bv 64 (u2_left y))
                 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            F' (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0x108))) fc' None m' (seg_rom psegs)).

  (** ** The loop, by the fuel: each Z_OK pass lowers the measure (INF_STUCK's progress conjunct, in u2_step) *)
  Lemma u2_loop : forall (k : nat) (Q : B * DS -> PState -> machine_state -> Prop) (n : Z) (x : u2st) (d : DS)
      (st : PState) (LBL : list block) (errv : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    u2M x < n -> n <= Z.of_nat k -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (d_alloc_n d) ->
    u2_mem x (u2_avail_in x) (u2_avail_out x) d st LBL errv m -> frm0 fc -> u2_X Q s5 s6 s7 s8 s9 s10 s11 ->
    implM psegs (zliftD raw_malloc raw_free req_zc G0 (ZcU2LiftU.u2_m B REST inb n x) d) st Q
      (MS (mkR ra (Z_to_bv 64 SP) gp tp q0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 slc) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 U2_MAX) (Z_to_bv 64 (u2_len x)) (Z_to_bv 64 (u2_left x))
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (u2_pc x)) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 HM HK BK PU MDL TK MM FRM KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold ZcU2StepU.u2M in HM. clear - HM HK B2 B3 B5 B6. lia.
    - assert (NPOS : 0 < n).
      { pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold ZcU2StepU.u2M in HM. clear - HM B2 B3 B5 B6. lia. }
      apply (u2_pass Q n x d st LBL errv m F fc ra q0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               NPOS BK PU MDL TK MM FRM).
      intros a1' d1 st1 LBL1 errv1 m' F' fc' ra' q0' t1' t2' c0 b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' BK' MDL' DB MM' FRM' RC.
      split.
      + intros E TKn PRn Mn.
        pose proof MM' as (_ & (_ & _ & _ & CAO') & _ & _ & MI' & _).
        replace (SP + AddrP.o_z_stream__avail_out) with (SP + 32) in CAO' by (clear; lia).
        pose proof BK' as (_ & _ & _ & _ & C5 & C6 & C7 & _). pose proof u2_cap as (CP & _).
        assert (ZO' : 0 <= ZIface.zlength (u2_out (ZcU2LiftU.u2_next x (fst a1')))) by (clear; zl; lia).
        assert (AOR' : 0 <= u2_avail_out (ZcU2LiftU.u2_next x (fst a1')) < 2^32) by (clear - C5 C6 C7 ZO' CP; zl; lia).
        assert (HM' : u2M (ZcU2LiftU.u2_next x (fst a1')) < n - 1) by (clear - Mn HM; lia).
        assert (HK' : n - 1 <= Z.of_nat k) by (clear - HK; lia).
        to_evt.
        (* +0x120: lw a0,40(sp) ; bnez a0,+0xc4 ; +0x128: j +0xe0 *)
        zstep. zstep.
        rewrite (ZcC2LoopP.sx32_eqb0 (u2_avail_out (ZcU2LiftU.u2_next x (fst a1')))) by exact AOR'.
        destruct (Z.eqb_spec (u2_avail_out (ZcU2LiftU.u2_next x (fst a1'))) 0) as [AY|AY].
        * cbv beta iota delta [negb]. zstep. apply evt_done.
          replace (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xbc))) with (Z_to_bv 64 (u2_pc (ZcU2LiftU.u2_next x (fst a1'))))
            by (unfold u2_pc; rewrite AY; reflexivity).
          exact (IH Q (n - 1) (ZcU2LiftU.u2_next x (fst a1')) d1 st1 LBL1 errv1 m' F' fc' ra' q0' t1' t2' _ b1 b2 b3 b4 b5 b6 b7
                    s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' HM' HK' BK' PRn MDL' TKn MM' FRM' KX).
        * cbv beta iota delta [negb]. apply evt_done.
          replace (Z_to_bv 64 (addr! (AddrP.f_uncompress2_z + 0xa0))) with (Z_to_bv 64 (u2_pc (ZcU2LiftU.u2_next x (fst a1'))))
            by (unfold u2_pc; replace (u2_avail_out (ZcU2LiftU.u2_next x (fst a1')) =? 0) with false
                  by (symmetry; apply Z.eqb_neq; exact AY); reflexivity).
          exact (IH Q (n - 1) (ZcU2LiftU.u2_next x (fst a1')) d1 st1 LBL1 errv1 m' F' fc' ra' q0' t1' t2' _ b1 b2 b3 b4 b5 b6 b7
                    s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' HM' HK' BK' PRn MDL' TKn MM' FRM' KX).
      + intros E.
        exact (KX (ZcU2LiftU.u2_next x (fst a1')) d1 st1 LBL1 errv1 m' F' fc' ra' q0' t1' t2' b1 b2 b3 b4 b5 b6 b7
                  t3' t4' t5' t6' BK' MDL' DB E RC MM' FRM').
  Qed.
End U2.
