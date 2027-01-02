(* unit-d            (         ):        's ZdEndWalkP at zlib's own hooks (zcfree, header 0), from
   ZcHookP.zc_zfree_raw; the image-free replay definitions are ZdEndWalkZU's (header 0). The text and proofs are
          's with the hook constants swapped. Its original comment follows.
           (Part D,           ): deflateEnd's walk at the REPLAY level on the set-16 PLAIN image, slot by slot, for
   KILL_DEF_P, the twin of                   The plain build keeps the state in a1 and strm->zfree in a3 and reloads
   both from the stream after each hook call (U reloads the state into a2 and re-checks its alignment). Each slot lemma
   runs one TRY_FREE: the replay's optional ZF and the machine from the slot's first load to the next slot's, in
   continuation-passing form, with the hook's step from HookRawP.zfree_hook_raw. The replay-side definitions (oZF, de_d,
   de_lb, de_slot) and de_rc are image-free and taken from ZdEndWalkU, qualified. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkZU.   (* image free: oZF, de_d, de_lb, de_slot, de_rc (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdEndRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookP.   (* zc_zfree_raw: qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the cells the rest of deflateEnd reads after a slot: the z_stream's state / zalloc / zfree / opaque, the four array
    pointers of the state, and the frame (any 32 bytes of cells) *)
Definition dep_carry (m : mem) (pv S opq PB HD PR WN FRA : Z) (FRc : list cell) : Prop :=
  rw_cells psegs m (pv + 56) (zs4_cells S AddrP.f_zcalloc AddrP.f_zcfree opq)
  /\ rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 PB)] /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 WN)]
  /\ rw_cells psegs m (S + 112) [C8 (Z_to_bv 64 PR)] /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 HD)]
  /\ rw_cells psegs m FRA FRc.

(** they stay across a call that keeps every client address of [LK] untouched *)
Lemma dep_carry_pres : forall (m m' : mem) LK SP pv S opq PB HD PR WN FRA FRc,
  dep_carry m pv S opq PB HD PR WN FRA FRc -> rpres LK SP (fun _ => False) m m' ->
  rclient_range LK SP (pv + 56) 32 -> rclient_range LK SP S 128 ->
  rclient_range LK SP FRA (Z.of_nat (cells_size FRc)) ->
  dep_carry m' pv S opq PB HD PR WN FRA FRc.
Proof.
  intros m m' LK SP pv S opq PB HD PR WN FRA FRc (ZS & C16 & C96 & C112 & C120 & FR) RP RZ RS RF.
  assert (SUB : forall off, 0 <= off -> off + 8 <= 128 -> rclient_range LK SP (S + off) 8).
  { intros off O1 O2. destruct RS as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
    - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - exists b. split; [exact Hb| lia]. }
  unfold dep_carry. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - eapply rpres_rw_cells; [exact RP| exact ZS| exact RZ| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C16| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C96| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C112| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C120| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact FR| exact RF| intros a _ []].
Qed.

Lemma dep_zs4_split : forall (m : mem) pv state za zf opq,
  rw_cells psegs m (pv + 56) (zs4_cells state za zf opq) ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 state)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)].
Proof.
  intros m pv state za zf opq H. unfold zs4_cells in H. rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  replace (pv + 56 + 8) with (pv + 64) in H by lia. replace (pv + 64 + 8) with (pv + 72) in H by lia.
  replace (pv + 72 + 8) with (pv + 80) in H by lia. exact H.
Qed.

(** a beqz on a pointer the stepper left as [Z.land P (2^64 - 1) = 0]: refuted by its bounds *)
Ltac landp_nz K := try rewrite ZdEndWalkZU.land_ff_mod in K; try (rewrite Z.mod_small in K by lia); lia.

Section DEP.
  Context {rc : runConstT}.
  Hypothesis ZFR : ZcHookP.zc_zfree_raw.

  (** the hook call of one TRY_FREE and the two reloads after it (a1 = the state, a3 = zfree); [retoff] is the hook's
      return offset. Leaves the goal at the next slot, closed by K *)
  Ltac dep_call HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv retoff :=
    apply evt_done;
    eapply implMD_liftP;
    [ eapply ZFR with (st := _) (LB := _) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB| exact TP]
    | ];
    cbv beta;
    let st2 := fresh "st2" in let ms2 := fresh "ms2" in let m2 := fresh "m2" in
    let E2 := fresh "E2" in let HP2 := fresh "HP2" in let SO2 := fresh "SO2" in let MI2 := fresh "MI2" in
    let ST2 := fresh "ST2" in let ERR2 := fresh "ERR2" in let AUX2 := fresh "AUX2" in let RP2 := fresh "RP2" in
    intros [] st2 ms2 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m2 & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2);
    subst ms2;
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + retoff)))) with (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + retoff)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]);
    let CAR2 := fresh "CAR2" in
    lazymatch type of CAR with dep_carry _ ?pv ?S ?opq ?PB ?HD ?PR ?WN ?FRA ?FRc =>
      assert (CAR2 : dep_carry m2 pv S opq PB HD PR WN FRA FRc)
        by (eapply dep_carry_pres; [exact CAR| | exact RZ| exact RS| left; lia];
            eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []])
    end;
    let ZS2 := fresh "ZS2" in let ZST2 := fresh "ZST2" in let ZZF2 := fresh "ZZF2" in
    pose proof CAR2 as (ZS2 & _ & _ & _ & _ & _);
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS2) as (ZST2 & _ & ZZF2 & _);
    apply evt_done; apply implM_modify_seq; apply implM_prefix';
    (* mv a0,s1 ; ld a1,56(s1) ; ld a3,72(s1) *)
    zstep; zstep; zstep;
    apply evt_done; eapply K; eassumption.

  (** pending_buf's TRY_FREE: + 0x5c .. + 0x80 (s1 := strm here) *)
  Lemma dep_pend : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    dep_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (ZdEndWalkZU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    ZdEndWalkZU.de_slot d LB ob p A n PB ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkZU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dep_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (ZdEndWalkZU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkZU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2' (Z_to_bv 64 AddrP.f_zcfree)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0x80))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkZU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 S) a2 (Z_to_bv 64 AddrP.f_zcfree) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0x5c))) fc None m (seg_rom psegs)).
  Proof.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0).
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    destruct ob as [b|]; cbn [ZdEndWalkZU.de_slot ZdEndWalkZU.oZF app ZdEndWalkZU.de_d ZdEndWalkZU.de_lb] in *.
    - (* a block: one hook call *)
      destruct SLOT as (LK0 & INB & EP).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. idtac.
      cbn [replayD]. apply implM_getD'. rewrite LK0. cbn beta iota.
      apply implMD_bind_cps.
      apply implM_prefix'.
      (* ld a2,16(a1) ; mv s1,a0 ; beqz a2 ; ld a0,80(a0) ; mv a1,a2 ; jalr a3 *)
      zstep. zstep. zstep. br_f_by B0 ltac:(landp_nz B0). try clear B0. zstep. zstep. zstep.
      subst PB.
      dep_call HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv 0x74.
    - (* NULL: skipped *)
      subst PB.
      apply implM_prefix'.
      (* ld a2,16(a1) ; mv s1,a0 ; beqz a2 (taken) *)
      zstep. zstep. zstep. br_t B0. try clear B0.
      apply evt_done. eapply K; try eassumption; [reflexivity| apply rpres_refl].
  Qed.

  (** the head / prev / window TRY_FREEs: ld a2,off(a1) ; beqz a2 ; ld a0,80(a0) ; mv a1,a2 ; jalr a3 ; the reloads *)
  Ltac dep_mid HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP SLOT K lo ab errv retoff P :=
    lazymatch type of SLOT with ZdEndWalkZU.de_slot _ _ ?o ?p ?A ?n _ =>
      destruct o as [b|]; cbn [ZdEndWalkZU.de_slot ZdEndWalkZU.oZF app ZdEndWalkZU.de_d ZdEndWalkZU.de_lb] in *;
      [ let LK0 := fresh "LK0" in let INB := fresh "INB" in let EP := fresh "EP" in
        destruct SLOT as (LK0 & INB & EP);
        let RA1 := fresh "RA1" in let RA2 := fresh "RA2" in let RA3 := fresh "RA3" in let RA4 := fresh "RA4" in
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _);
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4; idtac;
        cbn [replayD]; apply implM_getD'; rewrite LK0; cbn beta iota;
        apply implMD_bind_cps; apply implM_prefix';
        let B0 := fresh "B0" in
        zstep; zstep; br_f_by B0 ltac:(landp_nz B0); try clear B0; zstep; zstep; zstep;
        subst P;
        dep_call HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv retoff
      | subst P; apply implM_prefix';
        let B0 := fresh "B0" in
        zstep; zstep; br_t B0; try clear B0;
        apply evt_done; eapply K; try eassumption; [reflexivity| apply rpres_refl] ]
    end.

  Ltac dep_mid_intro :=
    intros Q rest d st LB LK m F fc ra sp gp tp t0 t1 t2 s0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S opq PB HD PR WN errv FRc ob p A n
           HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K;
    pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH;
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0);
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).

  (** head's TRY_FREE: + 0x80 .. + 0xa0 *)
  Lemma dep_head : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    dep_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (ZdEndWalkZU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    ZdEndWalkZU.de_slot d LB ob p A n HD ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkZU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dep_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (ZdEndWalkZU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkZU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2' (Z_to_bv 64 AddrP.f_zcfree)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xa0))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkZU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2 (Z_to_bv 64 AddrP.f_zcfree) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0x80))) fc None m (seg_rom psegs)).
  Proof. dep_mid_intro. dep_mid HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP SLOT K lo ab errv 0x94 HD. Qed.

  (** prev's TRY_FREE: + 0xa0 .. + 0xc0 *)
  Lemma dep_prev : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    dep_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (ZdEndWalkZU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    ZdEndWalkZU.de_slot d LB ob p A n PR ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkZU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dep_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (ZdEndWalkZU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkZU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2' (Z_to_bv 64 AddrP.f_zcfree)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xc0))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkZU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2 (Z_to_bv 64 AddrP.f_zcfree) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xa0))) fc None m (seg_rom psegs)).
  Proof. dep_mid_intro. dep_mid HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP SLOT K lo ab errv 0xb4 PR. Qed.

  (** window's TRY_FREE: + 0xc0 .. + 0xe0 *)
  Lemma dep_win : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    dep_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (ZdEndWalkZU.de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    ZdEndWalkZU.de_slot d LB ob p A n WN ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a2' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (ZdEndWalkZU.de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       dep_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (ZdEndWalkZU.de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (ZdEndWalkZU.de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2' (Z_to_bv 64 AddrP.f_zcfree)
                  a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xe0))) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZdEndWalkZU.oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 S) a2 (Z_to_bv 64 AddrP.f_zcfree) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xc0))) fc None m (seg_rom psegs)).
  Proof. dep_mid_intro. dep_mid HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP SLOT K lo ab errv 0xd4 WN. Qed.

  (** the state's ZFREE, strm->state = Z_NULL, the return value and the epilogue: + 0xe0 .. ret *)
  Lemma dep_state : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rao s0o s1o : word)
      (lo ab pv S opq PB HD PR WN stv : Z) (errv : word) (j : list byte) (bS : N) (pS : bptr) (AS nS : Z),
    RHEAP st LB m -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp + -32) -> ATOP <= lo -> lo + HOOK_STACK_P + 32 <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    dep_carry m pv S opq PB HD PR WN (bv_unsigned sp + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
    blk_lookup bS (d_blocks d) = Some (pS, nS) -> In (pS, AS, nS) LB -> S = AS ->
    0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
    (forall b, In b LK -> In b (lb_remove pS LB)) -> rclient_range LK (bv_unsigned sp + -32) (pv + 56) 32 ->
    (pv + 64 <= RERRNO \/ RERRNO + 4 <= pv + 56) -> (pv + 64 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= pv + 56) ->
    (pv + 64 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= pv + 56) -> pv + 64 <= ab ->
    -2^31 <= stv < 2^31 ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (lb_remove pS LB) m' -> ps_so st' = ps_so st -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
       rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rw_cells psegs m' (pv + 56) (zs4_cells 0 AddrP.f_zcalloc AddrP.f_zcfree opq) ->
       rpres (lb_remove pS LB) (bv_unsigned sp + -32) (fun a => pv + 56 <= a < pv + 64) m m' ->
       implM psegs (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove bS (d_blocks d)))) st' Q
         (MS (mkR rao sp gp tp t0' t1' t2' s0o s1o (Z_to_bv 64 (if stv =? 113 then -3 else 0)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc rao) fc None m' (seg_rom psegs))) ->
    implM psegs (replayD raw_malloc raw_free (ZF bS :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 stv) (Z_to_bv 64 pv) (Z_to_bv 64 pv)
               (Z_to_bv 64 S) a2 (Z_to_bv 64 AddrP.f_zcfree) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xe0))) fc None m (seg_rom psegs)).
  Proof.
    intros until nS. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR LKS INS ES PV0 PVH PV8 KEEP RZ DE DA PVF PVA STR K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (proj1 ST) as LO0. unfold HOOK_STACK_P in LOSP.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
    pose proof CAR as (ZS & _ & _ & _ & _ & FR0).
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pS, AS, nS) HP INS) as (RA1 & RA2 & RA3 & RA4 & _).
    cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. subst S.
    cbn [replayD]. apply implM_getD'. rewrite LKS. cbn beta iota.
    apply implMD_bind_cps. apply implM_prefix'.
    (* ld a2,80(a0) ; mv s1,a0 ; mv a0,a2 ; jalr a3 (a1 = the state already) *)
    zstep. zstep. zstep. zstep.
    apply evt_done.
    eapply implMD_liftP.
    { eapply ZFR with (st := st) (LB := LB) (p := pS) (A := AS) (n := nS) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INS| exact ERR| exact AUX| exact MI| rewrite USP; exact ST| exact ATL| rewrite USP; unfold HOOK_STACK_P; lia
        | rewrite USP; lia| exact AB| exact TP]. }
    cbv beta. intros [] st2 ms2
      (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
       & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
    subst ms2. rewrite USP in RP2, ST2.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xf0)))) with (Z_to_bv 64 (addr! (AddrP.f_deflateEnd + 0xf0)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (RP2' : rpres LK (bv_unsigned sp + -32) (fun _ => False) m m2)
      by (eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []]).
    assert (ZS2 : rw_cells psegs m2 (pv + 56) (zs4_cells AS AddrP.f_zcalloc AddrP.f_zcfree opq))
      by (eapply rpres_rw_cells; [exact RP2'| exact ZS| exact RZ| intros a _ []]).
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao])
      by (eapply rpres_rw_cells; [exact RP2'| exact FR0| left; lia| intros a _ []]).
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS2) as (ZST2 & ZZA2 & ZZF2 & ZOP2).
    clear ZS ZST ZZA ZZF ZOP FR0 CAR.
    apply evt_done. apply implM_modify_seq.
    assert (ERR2h : hide (rw_cells psegs m2 RERRNO [C4 errv])) by exact ERR2.
    assert (AUX2h : hide (rauxv_ok m2 ab)) by exact AUX2.
    clear ERR2 AUX2.
    pose proof (munch_refl [(pv + 56, pv + 64)] m2) as MU3.
    pose proof (wmono_refl psegs m2) as WM3.
    apply implM_prefix'.
    (* sd zero,56(s1) ; addi a0,s0,-113 ; snez ; addi ; andi a2 ; ld ra ; ld s0 ; ld s1 ; addi sp ; mv a0,a2 ; ret *)
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep. zstep. zstep.
    apply evt_done.
    rewrite (ZdEndWalkZU.de_rc stv STR).
    match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegs)] => set (m4 := mm) in * end.
    assert (RZ8 : rclient_range (lb_remove pS LB) (bv_unsigned sp + -32) (pv + 56) 8).
    { destruct RZ as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
      - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
      - exists b. split; [apply KEEP; exact Hb| lia]. }
    assert (WOK : rclient_write_ok (lb_remove pS LB) (pv + 56, pv + 64)).
    { replace (pv + 64) with (pv + 56 + 8) by lia. eapply rclient_range_wok; [| lia| exact RZ8]. lia. }
    unfold hide in ERR2h, AUX2h.
    eapply K.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3| constructor; [exact WOK| constructor]].
    - exact SO2.
    - assumption.
    - assumption.
    - eapply rw_cells_transport; [exact ERR2h| exact MU3| exact WM3| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia].
    - eapply rauxv_ok_frame; [exact AUX2h| exact MU3| exact WM3| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]].
    - unfold zs4_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
      replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
      replace (pv + 72 + 8) with (pv + 80) by lia.
      split; [assumption|]. split; [assumption|]. split; assumption.
    - eapply rpres_trans.
      + eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a []].
      + eapply rpres_of_munch'; [exact MU3| exact WM3|].
        intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; exact Hd| exact I].
  Qed.
End DEP.
