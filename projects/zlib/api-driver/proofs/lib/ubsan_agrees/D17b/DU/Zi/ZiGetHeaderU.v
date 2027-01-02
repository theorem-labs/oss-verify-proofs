(* pc-inflate (Part D,           ): ZI2_U's getheader field (ZiStmt2DU.inflateGetHeader_stmtU) on the graded UBSan build:
   inflateGetHeader(strm, head) stores head into the state (+48) and 0 into head->done (+72).
   Proved against the statement with             's two ZI_GH premises (                        ): (a) the header struct
   in one block of LB (the done store's client-write license), (b) the header's ranges apart (its buffers off the done
   field). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq GzHeader.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU ZtRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_stdout_write.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiEndWalkU ZiEndWalkUProof ZiLawsU ZiUpdU ZiApiU ZiHeadUpdU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the low byte of the wrap word (lbu), masked with 2: the model's test *)
Lemma wrap2_byte : forall w, Z.land (bv_unsigned (zx8 (Z_to_bv 64 w))) 2 = Z.land w 2.
Proof.
  intros w. unfold zx8.
  assert (E : bv_unsigned (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 w) mod 2 ^ 8)) = w mod 2 ^ 8).
  { rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
    rewrite (Z.mod_small (w mod 2 ^ 64 mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound (w mod 2 ^ 64) (2 ^ 8) ltac:(lia)); lia).
    apply Z.mod_mod_divide. exists (2 ^ 56). reflexivity. }
  rewrite E. rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity.
Qed.

(** two ranges whose addresses satisfy exclusive predicates are apart *)
Lemma apart_pointwise : forall (P Q : Z -> Prop) a n b k, 0 < n -> 0 < k ->
  (forall x, a <= x < a + n -> P x) -> (forall x, b <= x < b + k -> Q x) -> (forall x, P x -> Q x -> False) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros P Q a n b k N K HP HQ HPQ.
  destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + k) a) as [L'|L']; [right; exact L'|].
  exfalso. apply (HPQ (Z.max a b)); [apply HP | apply HQ]; lia.
Qed.

(** the header ranges: the struct first, then the buffers, each apart from the struct *)
Lemma apart_head0 : forall r0 rs r, ZtRepU.ranges_apart (r0 :: rs) -> In r rs -> fst r0 + snd r0 <= fst r \/ fst r + snd r <= fst r0.
Proof.
  intros r0 rs r AP Hin. destruct (In_nth_error rs r Hin) as (j & Hj).
  apply (AP O (S j) r0 r); [discriminate| reflexivity| exact Hj].
Qed.

Lemma hfp_struct : forall HA id g s x, HA id = Some s -> s <= x < s + 80 -> ZtHrepU.hfp HA id g x.
Proof.
  intros HA id g s x Hs Hx. exists (s, Z.of_N SIZEOF_gz_header). split; [| cbn [fst snd]; unfold SIZEOF_gz_header; lia].
  unfold ZtRepU.head_ranges. rewrite Hs. apply in_or_app. left. left. reflexivity.
Qed.

(** a buffer's bytes after a call that leaves its range alone *)
Lemma obuf_agree : forall (m m' : mem) HA key o,
  ZtHrepU.obuf_cells0 m HA key o ->
  (forall p l, o = Some l -> HA key = Some p -> forall x, 0 <= x < 2^64 -> p <= x < p + Z.of_nat (length l) ->
     m' (wa x) = m (wa x)) ->
  ZtHrepU.obuf_cells0 m' HA key o.
Proof.
  intros m m' HA key [l|] H AG; [|exact I]. destruct H as (p & Hp & RW & B0 & B1 & B2 & BF).
  exists p. split; [exact Hp|]. split; [| auto].
  eapply ZdLawsU.rw_cells_agree; [exact RW|]. intros x Hx. unfold ZtRepU.zbytes in Hx. cbn in Hx.
  apply (AG p l eq_refl Hp); lia.
Qed.

(** the header after `head->done = 0`: every other cell of the struct and the buffers kept *)
Lemma hrep_set_done : forall (m m' : mem) HA id g s,
  ZtHrepU.hrep m HA id g -> HA id = Some s -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (id, g)) ->
  (forall x, 0 <= x < 2^64 -> ZtHrepU.hfp HA id g x -> ~ (s + 72 <= x < s + 76) -> m' (wa x) = m (wa x)) ->
  rw_cells psegs m' (s + 72) [C4 (Z_to_bv 64 0)] ->
  ZtHrepU.hrep m' HA id (gzh_set_done g 0).
Proof.
  intros m m' HA id g s (Hid & (s0 & Hs0 & GC) & OE & ON & OC) Hs AP AG DN.
  rewrite Hs in Hs0. injection Hs0 as E0. subst s0.
  destruct GC as (S0 & S8 & SH & ex & nm & cm & PE & PN & PC & C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & RGS).
  assert (AGS : forall x, s <= x < s + 80 -> ~ (s + 72 <= x < s + 76) -> m' (wa x) = m (wa x))
    by (intros x Hx Hn; apply AG; [lia| exact (hfp_struct HA id g s x Hs Hx)| exact Hn]).
  unfold ZtRepU.head_ranges in AP. rewrite Hs in AP. cbn [app] in AP.
  assert (AGB : forall key o p l, o = Some l -> HA key = Some p -> In (p, Z.of_nat (length l)) (ZtRepU.obuf_range HA key o) ->
                  In (p, Z.of_nat (length l)) (ZtRepU.obuf_range HA (ZtRepU.hkey id 1) (gzh_extra g) ++ ZtRepU.obuf_range HA (ZtRepU.hkey id 2) (gzh_name g)
                                                ++ ZtRepU.obuf_range HA (ZtRepU.hkey id 3) (gzh_comment g)) ->
                  forall x, 0 <= x < 2^64 -> p <= x < p + Z.of_nat (length l) -> m' (wa x) = m (wa x)).
  { intros key o p l Eo Hp _ Hin x H64 Hx. pose proof (apart_head0 _ _ _ AP Hin) as Ap. cbn [fst snd] in Ap. unfold SIZEOF_gz_header in Ap.
    apply AG; [exact H64| | lia]. exists (p, Z.of_nat (length l)). split; [| cbn [fst snd]; lia].
    unfold ZtRepU.head_ranges. rewrite Hs. right. exact Hin. }
  split; [exact Hid|]. cbn [gzh_set_done gzh_extra gzh_name gzh_comment]. split; [| split; [| split]].
  - exists s. split; [exact Hs|]. unfold ZtRepU.gzh_cells.
    split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. exists ex, nm, cm.
    split; [exact PE|]. split; [exact PN|]. split; [exact PC|].
    cbn [gzh_set_done gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
         gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    repeat match goal with
           | |- _ /\ _ => split
           | |- rw_cells _ _ (s + 72) _ => exact DN
           | C : rw_cells _ m ?a ?cs |- rw_cells _ _ ?a ?cs =>
               eapply ZdLawsU.rw_cells_agree; [exact C| intros x Hx; cbn in Hx; apply AGS; lia]
           end; try lia.
  - eapply obuf_agree; [exact OE|]. intros p l Eo Hp. apply (AGB (ZtRepU.hkey id 1) (gzh_extra g) p l Eo Hp).
    + unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
    + apply in_or_app. left. unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
  - eapply obuf_agree; [exact ON|]. intros p l Eo Hp. apply (AGB (ZtRepU.hkey id 2) (gzh_name g) p l Eo Hp).
    + unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
    + apply in_or_app. right. apply in_or_app. left. unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
  - eapply obuf_agree; [exact OC|]. intros p l Eo Hp. apply (AGB (ZtRepU.hkey id 3) (gzh_comment g) p l Eo Hp).
    + unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
    + apply in_or_app. right. apply in_or_app. right. unfold ZtRepU.obuf_range. rewrite Eo, Hp. left. reflexivity.
Qed.

Section GetHeaderU.
  Context {rc : runConstT}.

  Theorem getheader_U10 : forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : gz_header),
      zi_pure_pre ZiRepU.srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> ZtHrepU.hrep m HA hid h ->
      (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
      ZtRepU.ranges_apart (ZtRepU.head_ranges HA (hid, h)) ->
      (forall a, ZtHrepU.hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
      evt psegs
        (fun ms' => let '(ist_r, h') := InflateApi2.inflateGetHeader_m ist hid h in let '(ist', rcv) := ist_r in
           -2^31 <= rcv < 2^31
           /\ ZiStmt2DU.zi_pure_postP ZiRepU.srep_inf (fun a => X_state L ist a \/ ZtHrepU.hfp HA hid h a) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                L HA pv lo ab m rcv z ist' (fun m' => ZtHrepU.hrep m' HA hid h') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZiStmt2DU.U_INFLATEGETHEADER) fc None m (seg_rom psegs)).
  Proof.
    intros until h. intros PRE HID0 HAh HP0 HR (hb & HBin & HB0 & HB1) APH HFP.
    destruct PRE as (SR & HP & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & PVz & PV8z & PVR & IBL).
    pose proof SR as SR0.
    destruct (ZiApiU.srep_inf_open_r _ _ _ _ _ _ SR) as (st' & S & W & hh & (SQ & RQ) & SAt & ZS4 & SM & WRS & S8 & SLO & SHI & PV0 & PV8 & PVH & MR).
    assert (EWR : is_wrap st' = is_wrap ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & GZ0 & SC & _). pose proof (IS6.is6_wrap _ _ _ _ SC) as CWR. pose proof (IS6.is6_head _ _ _ _ SC) as CHD.
    unfold Segs6u.s6u_segs in CWR, CHD. cbn [is_wrap is_head iset_head] in CWR, CHD.
    assert (WRC : rw_cells psegs m (S + 16) [C4 (Z_to_bv 64 (is_wrap st'))]) by (eapply ZiUpdU.cell_rw_C4; [exact CWR| exact WRS| lia| lia]).
    assert (HDC : rw_cells psegs m (S + 56) [C8 (Z_to_bv 64 hh)]) by (eapply ZiUpdU.cell_rw_C8; [exact CHD| exact WRS| lia| lia]).
    apply ZiEndWalkUProof.zs4_cells_split in ZS4. destruct ZS4 as (ZST & ZZA & ZZF & ZOP).
    apply ZiEndWalkUProof.strm_mode_split in SM. destruct SM as (ISTRM & IMODE).
    pose proof (@ATOP_lo rc) as AL. unfold HEAD, SYNC in MR. unfold ZI_STACK_U in LOSP.
    (* the header's struct: its done cell, 8-aligned *)
    pose proof HR as (HID & (hs & Hhs & GC) & _). rewrite HAh in Hhs. injection Hhs as Ehs. subst hs.
    destruct GC as (HS0 & HS8 & HSH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DNC & _).
    (* the state's struct: one of LB's blocks; its head field is in X_state *)
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. apply orb_false_iff. unfold HEAD, SYNC. split; apply Z.ltb_ge; lia. }
    assert (ESB : is_self_blk st' = is_self_blk ist).
    { destruct SQ as (E & _). unfold InflateIeq.icoreq in E. injection E. intros. assumption. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & (GS & _) & _). rewrite ESB in GS.
    destruct (ZiUpdU.struct_blk L LB ist S GS IBL) as (sb & SBin & SB0 & SB1). unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE in SB1.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP SBin) as (BR0 & BR1 & BR2 & BR3 & BR4).
    assert (RR : rclient_range LB (bv_unsigned sp) S 7176) by (right; right; exists sb; split; [exact SBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RR ltac:(lia) ltac:(lia)) as (DE & DA).
    (* the header's struct: in its block of LB, under ATOP *)
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ hb HP HBin) as (HQ0 & HQ1 & HQ2 & HQ3 & HQ4).
    assert (RRH : rclient_range LB (bv_unsigned sp) hp 80) by (right; right; exists hb; split; [exact HBin| lia]).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP RRH ltac:(lia) ltac:(lia)) as (DEh & DAh).
    assert (WOK1 : rclient_write_ok LB (S + 56, S + 64)) by (right; right; exists sb; cbn [fst snd]; split; [exact SBin| lia]).
    assert (WOK2 : rclient_write_ok LB (hp + 72, hp + 76)) by (right; right; exists hb; cbn [fst snd]; split; [exact HBin| lia]).
    assert (XS : forall a, S + 56 <= a < S + 64 -> X_state L ist a).
    { intros a Ha. unfold X_state.
      apply (ZdLawsU.grant_in L (is_self_blk ist) S ZiRepU.IS_SIZE a); [exact GS| apply ZiLawsU.in_inf_self| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia]. }
    assert (APS : S + 64 <= hp \/ hp + 80 <= S + 56).
    { pose proof (apart_pointwise (fun a => X_state L ist a) (fun a => ZtHrepU.hfp HA hid h a) (S + 56) 8 hp 80
                    ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply XS; lia) ltac:(intros x Hx; exact (hfp_struct HA hid h hp x HAh Hx))
                    ltac:(intros x Px Qx; exact (proj2 (HFP x Qx) Px))) as A1.
      lia. }
    pose proof (munch_refl [(S + 56, S + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (ERRh : hide (rw_cells psegs m RERRNO [C4 errv])) by exact ERR. clear ERR.
    assert (HRh : hide (ZtHrepU.hrep m HA hid h)) by exact HR. clear HR.
    assert (DNCh : hide (rw_cells psegs m (hp + 72) [C4 (Z_to_bv 64 (gzh_done h))])) by exact DNC. clear DNC.
    (* mv a2,a0 ; li a0,-2 ; beqz a2 ; andi a3,a2,7 ; bnez a3 (trap) *)
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
    (* ld zalloc ; beqz ; ld zfree ; beqz ; ld state ; beqz ; andi ; bnez *)
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
    (* ld strm ; beq (taken) *)
    zstep. zstep. bt B6.
    (* lw mode ; lui ; addi ; addw ; li 32 ; bgeu (not taken) *)
    zstep. rewrite (Stdio_pure.sx32_small (is_mode ist)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ZiEndWalkUProof.swrap_mode_e (is_mode ist)) by lia. bf B7.
    (* lbu wrap ; andi 2 ; beqz *)
    apply F_stdout_write.rw_cells_C4_CB4 in WRC.
    zstep. zstep. zstep. rewrite wrap2_byte, EWR.
    destruct (Z.eq_dec (Z.land (is_wrap ist) 2) 0) as [W2|W2].
    - (* no gzip wrapper: Z_STREAM_ERROR, nothing written *)
      br_t_by B8 ltac:(lia).
      zstep. apply evt_done.
      replace (InflateApi2.inflateGetHeader_m ist hid h) with (ist, Z_STREAM_ERROR, h)
        by (unfold InflateApi2.inflateGetHeader_m; rewrite CK, (proj2 (Z.eqb_eq _ _) W2); reflexivity).
      cbv beta iota. split; [unfold Z_STREAM_ERROR; lia|]. unfold hide in ERRh, HRh.
      unfold ZiStmt2DU.zi_pure_postP. do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact HP|]. split; [exact ERRh|]. split; [exact AUX|].
      split; [exact MI|]. split; [exact ST|]. split; [apply rpres_refl|]. split; [exact SR0| exact HRh].
    - br_f_by B8 ltac:(lia).
      (* sd a1,48(a3) *)
      zstep.
      rename m0 into m1. rename MU into MU1. rename WM into WM1.
      (* the state at the first store's memory: srep_inf with the new head *)
      assert (SR1 : ZiRepU.srep_inf m1 L HA pv z (iset_head ist hid)).
      { unfold ZiRepU.srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x, ZiRepU.srep_inf_x_hz. exists (iset_head st' hid).
        split; [split; [apply ZiHeadUpdU.seq_upd_head; exact SQ| exact RQ]|]. exists S, W, hp.
        assert (AG1 : forall x, 0 <= x < 2^64 -> x < S + 56 \/ S + 56 + 8 <= x -> m1 (wa x) = m (wa x)).
        { intros x Hx Ho. apply MU1. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
        pose proof (CellBridge.rw_cells_C8_cell psegs _ _ _ HDC) as CH1. rewrite unsigned_lit in CH1 by lia.
        pose proof SAt as (_ & _ & _ & _ & _ & RG0 & _ & _ & _ & IV0).
        eapply ZiHeadUpdU.srep_inf_at_upd_head with (a := S + 56) (k := 8);
          [exact SAt| exact AG1| exact WM1| lia| lia| left; lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia
          | eapply (ZiHeadUpdU.is6_set_head m m1 S _ (iset_head st' hid) hh hp);
              [exact SC| lia| unfold ZiRepU.IS_SIZE, ISLayout.isl_SIZE; lia| exact AG1| exact CH1]
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| | exact RG0| exact IV0].
        unfold ZRepU.gzh_addr. cbn [is_head iset_head]. rewrite (proj2 (Z.eqb_neq hid 0) HID0). split; [lia|]. split; [exact HAh| lia]. }
      assert (SR1h : hide (ZiRepU.srep_inf m1 L HA pv z (iset_head ist hid))) by exact SR1. clear SR1.
      assert (MU1h : hide (munch [(S + 56, S + 64)] m m1)) by exact MU1.
      assert (WM1h : hide (wmono psegs m m1)) by exact WM1.
      assert (DNC1 : rw_cells psegs m1 (hp + 72) [C4 (Z_to_bv 64 (gzh_done h))]).
      { unfold hide in DNCh. eapply rw_cells_transport; [exact DNCh| exact MU1| exact WM1| cbn [disjoint_from]; simpl_sizes; lia]. }
      clear MU1 WM1.
      assert (HDCh : hide (rw_cells psegs m1 (S + 56) [C8 (Z_to_bv 64 hp)])) by exact HDC. clear HDC.
      pose proof (munch_refl [(hp + 72, hp + 76)] m1) as MU. pose proof (wmono_refl psegs m1) as WM.
      (* beqz a1 ; andi a0,a1,7 ; bnez a0 (trap) *)
      zstep. bf B9. zstep. zstep. br_f_by B10 ltac:(apply B10; apply land7_mod8; lia).
      (* sw zero,72(a1) ; ret *)
      zstep. zstep. apply evt_done.
      rewrite (land7_mod8 hp ltac:(lia) HS8).
      replace (InflateApi2.inflateGetHeader_m ist hid h) with (iset_head ist hid, Z_OK, gzh_set_done h 0)
        by (unfold InflateApi2.inflateGetHeader_m; rewrite CK, (proj2 (Z.eqb_neq _ _) W2); reflexivity).
      cbv beta iota. split; [unfold Z_OK; lia|].
      unfold hide in ERRh, HRh, SR1h, MU1h, WM1h, HDCh.
      (* the two stores' footprint: [S + 56, S + 64), then [hp + 72, hp + 76) *)
      assert (MUa : munch [(S + 56, S + 64); (hp + 72, hp + 76)] m m0).
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (Hx1 & Hx2 & _).
        rewrite (MU x) by (cbn [outside]; split; [exact Hx2| exact I]). apply MU1h. cbn [outside]. split; [exact Hx1| exact I]. }
      assert (WMa : wmono psegs m m0) by (eapply wmono_trans; [exact WM1h| exact WM]).
      (* an address of the header is not in the state's block, nor in the stream *)
      assert (HX : forall a, ZtHrepU.hfp HA hid h a -> ~ (S + 56 <= a < S + 64)).
      { intros a Ha Hin. exact (proj2 (HFP a Ha) (XS a Hin)). }
      unfold ZiStmt2DU.zi_pure_postP. do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUa| exact WMa| constructor; [exact WOK1| constructor; [exact WOK2| constructor]]]|].
      split; [eapply rw_cells_transport; [exact ERRh| exact MUa| exact WMa| cbn [disjoint_from]; simpl_sizes; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MUa| exact WMa| constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]]|].
      split; [exact MI|]. split; [exact ST|].
      split.
      { eapply rpres_of_munch'; [exact MUa| exact WMa|]. intros a Ha HC HXa. cbn [outside]. split; [| split; [| exact I]].
        - intros Hin. apply HXa. left. exact (XS a Hin).
        - intros Hin. apply HXa. right. exact (hfp_struct HA hid h hp a HAh ltac:(lia)). }
      split.
      { (* the first store's state, framed over the done store: the header is apart from the stream and its blocks *)
        apply (ZiLawsU.srep_inf_frame_ok m1 m0 L HA pv z (iset_head ist hid) SR1h).
        intros a Ha.
        assert (NO : ~ (hp + 72 <= a < hp + 76)).
        { intros Hin. destruct (HFP a (hfp_struct HA hid h hp a HAh ltac:(lia))) as (N1 & N2). destruct Ha as [Ha|Ha]; contradiction. }
        assert (A64 : 0 <= a < 2^64).
        { destruct Ha as [Ha | (b & blk & Hb & Lb & Ha)]; [unfold fp_strm, SIZEOF_z_stream in Ha; lia|].
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (IBL b blk Hb Lb)) as (Q0 & _ & _ & Q3 & _). lia. }
        apply MU. rewrite wa_unsigned by exact A64. cbn [outside]. split; [exact NO| exact I]. }
      { (* the header: done = 0, the rest kept *)
        eapply hrep_set_done; [exact HRh| exact HAh| exact APH| | exact DNC1].
        intros x H64 Hx Hn. rewrite (MU (wa x)) by (rewrite wa_unsigned by exact H64; cbn [outside]; split; [exact Hn| exact I]).
        apply MU1h. rewrite wa_unsigned by exact H64. cbn [outside]. split; [exact (HX x Hx)| exact I]. }
  Qed.

  (** ZI2_U's field, as ZiStmt2DU r11 states it *)
  Theorem getheader_U : ZiStmt2DU.inflateGetHeader_stmtU ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof. unfold ZiStmt2DU.inflateGetHeader_stmtU. intros. eapply getheader_U10; eassumption. Qed.
End GetHeaderU.
