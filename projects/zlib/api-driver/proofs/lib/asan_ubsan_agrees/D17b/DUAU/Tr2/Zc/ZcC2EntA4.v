(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2EntA4.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   Retarget: AU-FIXED's image range (the hex spelling) in the AU form.
   Stale comment addresses of older listings written as symbol + offset, comment values in words (comments only). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                             (0 patches). A MECHANICAL twin: no patch; only the Require rules and the whole-image constants. Every statement is the template's, word for word. *)
(* reloc14 facaeb03bc9fb1a084bf78700731d5aa *)
(* unit-d            (ZC on ASan, W1 block 1d;          ): compress2 from its entry to the return of
   __asan_stack_malloc_2 (+0x80), at the machine-state level of the statement (evtF over MS): ZcC2EntA1's prologue, then
   FrameOccA.stack_malloc_occ6a for class 2 (use-after-return on, a free class-2 slot), with the heap kept across the
   prologue's stores (AI_frame: the save area is client stack). The post names the fake frame F, the registers the
   rest of the entry reads, the save area, frame 24 (the source) and FrameOccA's facts about F and the memory.
             's ZIBA/IbEntA4a.ib_entry_pre at compress2's frame (ZC_STACK_A's 65536 bytes of stack). NEW. *)
(* zlib 1.4 (              ,           , after       's 1.4 c2_pro_a): the walk starts at compress2_z's entry (pcz_c2 =
   AddrAU.f_compress2_z, compress2_z + 0x0; compress2 and compress are wrappers, walked in ZcC2MainA), and the post names the 1.4
   register roles: s6 (x22) = source, s8 (x24) = dest, s11 (x27) = the shadow base; the prologue no longer stores the
   source at FA + 24. The stack it asks below compress2_z's sp is 65472 bytes (ZC_STACK_A less 64: the wrappers'
   frames, 32 for compress / compress2 and 48 for uncompress2, sit between the statement's sp and compress2_z's). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Step Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.

(** a silent footprint run from a full-register state, then the walk on from its end (            's A_sdbF lemma) *)
Lemma zc_evtF_of_mstepsF_mkR' : forall segs RNG (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word)
    (fc : bv 32) (m m' ro : word -> option byte) (R' : bvmap 5 word),
  RF.rfull R ->
  mstepsF segs RNG (@OP.mkst (OP.mkFP F fc) R pc m ro) (@OP.mkst (OP.mkFP F fc) R' pc' m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     evtF segs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F pc' fc None m' ro)) ->
  evtF segs RNG Q (MS R F pc fc None m ro).
Proof.
  intros segs RNG Q R F pc pc' fc m m' ro R' HR HS HQ.
  rewrite !BK.mkst_MS in HS.
  pose proof (RF.msteps_rfull segs _ _ (mstepsF_msteps segs RNG _ _ HS) HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  destruct (HQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as (ms2 & H2 & HQ2).
  exists ms2. split; [| exact HQ2]. eapply mstepsF_trans; [exact HS|]. rewrite E. exact H2.
Qed.

(** a zero-shadow fact over an aligned piece of an aligned zero-shadow range *)
Lemma zc_shz0_mid : forall (m : word -> option byte) P len Q n, shz0 s6a_segs m P len -> P mod 8 = 0 -> 0 <= P ->
  Q mod 8 = 0 -> P <= Q -> Q + n <= P + len -> len mod 8 = 0 -> n mod 8 = 0 -> 0 < n -> shz0 s6a_segs m Q n.
Proof.
  intros m P len Q n H HP HP0 HQ PQ QL Hl Hn Hn0.
  assert (Ea : exists a, Q = P + 8 * a /\ 0 <= a) by (exists ((Q - P) / 8); Z.div_mod_to_equations; split; lia).
  assert (Eb : exists b, n = 8 * b /\ 0 < b) by (exists (n / 8); Z.div_mod_to_equations; split; lia).
  assert (Ec : exists c, len = 8 * (((Q - P) / 8) + n / 8 + c) /\ 0 <= c)
    by (exists ((P + len - Q - n) / 8); Z.div_mod_to_equations; split; lia).
  destruct Ea as (a & -> & Ha). destruct Eb as (b & -> & Hb). destruct Ec as (c & Elen & Hc).
  replace ((P + 8 * a - P) / 8) with a in Elen by (Z.div_mod_to_equations; lia).
  replace (8 * b / 8) with b in Elen by (Z.div_mod_to_equations; lia).
  rewrite Elen in H. clear Elen.
  assert (H1 : shz0 s6a_segs m (P + 8 * a) (8 * (b + c)) \/ (b + c = b /\ shz0 s6a_segs m (P + 8 * a) (8 * b))).
  { destruct (Z.eq_dec a 0) as [-> | Ha0].
    - left. replace (P + 8 * 0) with P by lia. replace (0 + b + c) with (b + c) in H by lia. exact H.
    - left. replace (a + b + c) with (a + (b + c)) in H by lia.
      exact (proj2 (proj1 (shz0_split m P a (b + c) HP HP0 ltac:(lia) ltac:(lia)) H)). }
  assert (HQ8 : (P + 8 * a) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct H1 as [H1 | (_ & H1)]; [| exact H1].
  destruct (Z.eq_dec c 0) as [-> | Hc0].
  - replace (b + 0) with b in H1 by lia. exact H1.
  - exact (proj1 (proj1 (shz0_split m (P + 8 * a) b c HQ8 ltac:(lia) Hb ltac:(lia)) H1)).
Qed.

Lemma ret_pc_c2ret0 : ret_pc (zw pcz_c2ret0) = zw pcz_c2ret0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma c2_saved_off : forall r o, In (r, o) c2_saved -> 56 <= o <= 152.
Proof.
  intros r o H. unfold c2_saved in H. cbn [In] in H.
  repeat (destruct H as [H | H]; [inversion H; lia |]). destruct H.
Qed.

Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Section Pre.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM2 : FrameOccA.stack_malloc_occ6a AHEAPa 2.

  (** what holds at __asan_stack_malloc_2's return: the frame F, the registers, the save area, frame 24, the heap with
      F, FrameOccA's facts on F, and how the memory relates to the call's *)
  Definition c2_pre_post (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (R0 : bvmap 5 word) (sp dst dlc src slen level : Z)
      (ms' : machine_state) : Prop :=
    exists (F : Z) (R : bvmap 5 word) (M : word -> option byte),
      ms' = MS R FR (zw pcz_c2ret0) fc None M (seg_rom psegs) /\ RF.rfull R
      /\ getr R 2 = zw (fz_of sp) /\ getr R 8 = zw sp /\ getr R 9 = zw (fz_of sp) /\ getr R 10 = zw F
      /\ getr R 19 = zw dlc /\ getr R 20 = zw slen /\ getr R 22 = zw src /\ getr R 23 = zw level /\ getr R 24 = zw dst
      /\ getr R 27 = zw SHB
      /\ getr R 1 = zw pcz_c2ret0 /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4
      /\ (forall r o, In (r, o) c2_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M (sp - ZC_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M (sp - ZC_SAVE) 8 0
      /\ AHEAPa L RNG st (FKBo 2 F :: LBk) M
      /\ 0 < F /\ F mod 64 = 0
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F
      /\ F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 2
           <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
      /\ shz0 s6a_segs M F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ shw s6a_segs M F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 2)
      /\ (exists (j0 j1 j2 : word) (junk : list byte),
            Step.rw_cells s6a_segs M F [C8 j0; C8 j1; C8 j2;
                                        CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 2 - 32)) junk;
                                        C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 2 F))])
      /\ Mem.mem_inv s6a_segs M /\ RtCellsA.rt_cellsA M /\ stk_shz0 s6a_segs M (fz_of sp) 4096
      /\ (forall x : word, ~ (fz_of sp <= bv_unsigned x < sp) ->
            ~ in_franges (FrameA.fake_out L ++ stk_out (fz_of sp) 4096) (bv_unsigned x) -> M x = m x)
      /\ FrameA.fk_keep LBk m M
      /\ (forall x : word, m x <> None -> M x <> None).

  Lemma c2_entry_pre : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slen level : Z),
    AHEAPa L RNG st LBk m -> FrameOccA.sm_free L LBk 2 -> Mem.mem_inv s6a_segs m -> RtCellsA.rt_cellsA m ->
    stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 65472 <= bv_unsigned sp ->
    bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
    stk_shz0 s6a_segs m (bv_unsigned sp) 65472 -> tp = zw RATP_A ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    0 <= src < 2 ^ 64 ->
    evtF psegs RNG
      (c2_pre_post L RNG st LBk m FR fc
         (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slen) (zw level)
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (bv_unsigned sp) dst dlc src slen level)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slen) (zw level)
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (zw pcz_c2) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG st LBk m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dst dlc src slen level AH SMF MI RTC STK HAT HHI HLO HTOP HSP SZ HTP RLO RIMG RFK Hsrc.
    subst tp.
    set (R0 := mkR ra sp gp (zw RATP_A) t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slen) (zw level)
                   a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    set (SP := bv_unsigned sp) in *.
    pose proof (fz_of_bounds SP) as (Fa1 & Fa2). unfold ZC_SAVE in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ AH)
      as (Ly1 & Ly2 & Ly3 & Ly4 & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAU.img_hi in assert (Ei : AddrAU.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    pose proof RTC as (SHB0 & UAR0 & GOT0 & _).
    pose proof (shbase_cells s6a_segs m SHB0) as (CSG & CSV).
    pose proof (uar_on_cell s6a_segs m UAR0) as CU.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.rw_cells_C8_cell s6a_segs m _ _ GOT0) as CUG.
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (fz_of SP) (SP - fz_of SP) STK ltac:(lia) ltac:(lia) ltac:(lia)) as MF.
    destruct (@c2_pro_a (OP.mkFP FR fc) RNG m R0 SP ltac:(subst R0; subst SP; rewrite zw_u; reflexivity)
                ltac:(lia) ltac:(lia) CUG CU CSG CSV ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_10 & R1_27 & R1_19 & R1_20 & R1_22 & R1_23 & R1_24 & FR1 & SV1
          & C0 & AG1 & G1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ AH)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    assert (UFA : bv_unsigned (zw (fz_of SP)) = fz_of SP) by (apply u_zw_small; lia).
    (* the memory after the prologue: only the save area and the frame below it changed, and they are client stack *)
    assert (AG1' : agree_out [(fz_of SP, SP - fz_of SP)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(fz_of SP, SP - fz_of SP)] 0 AddrAU.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    assert (HA1 : AHEAPa L RNG st LBk M1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LBk m M1 [(fz_of SP, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m M1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    pose proof RTC1 as (SHB1 & UAR1 & _).
    assert (MF2 : mapped m (fz_of SP - 4096) 4096) by (eapply ZdDeflRepA.mapped_of_stkA; [exact STK | lia | lia | lia]).
    assert (SZ1 : stk_shz0 s6a_segs M1 (fz_of SP) 4096).
    { unfold stk_shz0 in SZ |- *.
      assert (S0 : shz0 s6a_segs m (fz_of SP - 4096) 4096).
      { eapply (zc_shz0_mid m (SP - 65472) 65472); [exact SZ | Z.div_mod_to_equations; lia | lia | Z.div_mod_to_equations; lia
          | lia | lia | reflexivity | reflexivity | lia]. }
      eapply (shz0_agree s6a_segs _ m M1); [exact AG1' | | exact S0].
      intros x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia. }
    (* what __asan_stack_malloc_2 may change lies below the save area's frame or in the fake stack: the frame and the
       image are outside it *)
    assert (DJF : forall x, fz_of SP <= x < SP \/ 0 <= x < AddrAU.img_hi ->
              ~ in_franges (FrameA.fake_out L ++ stk_out (fz_of SP) FrameA.SM_STK) x).
    { intros x Hx. cbn [FrameA.fake_out stk_out app in_franges].
      unfold shadow_of, SHB, nshz, FrameA.SM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    (* the prologue's run, then the call *)
    eapply (zc_evtF_of_mstepsF_mkR' psegs RNG _ R0 FR (zw pcz_c2) (zw pcz_sm2) fc m M1 (seg_rom psegs) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & _ & _ & _ & _ & _ & _ & _ & _ & g19 & g20 & _ & g22 & g23 & g24
          & _ & _ & g27 & _).
    subst R1.
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g10 in R1_10.
    rewrite g27 in R1_27. rewrite g19 in R1_19. rewrite g20 in R1_20. rewrite g22 in R1_22. rewrite g23 in R1_23.
    rewrite g24 in R1_24.
    pose proof (FR1 (3%bv) eq_refl) as X3. rewrite g3 in X3.
    pose proof (FR1 (4%bv) eq_refl) as X4. rewrite g4 in X4.
    clear g1 g2 g3 g4 g8 g9 g10 g19 g20 g22 g23 g24 g27 FR1 MS1.
    subst x1 x2 x3 x4 x8 x9 x10 x19 x20 x22 x23 x24 x27.
    eapply evtF_cut.
    { eapply (HSM2 L RNG st LBk M1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc 192 lo);
        rewrite ?UFA.
      - unfold FrameA.stkm_class. lia.
      - exact HA1.
      - exact UAR1.
      - exact SHB1.
      - exact MI1.
      - unfold FrameA.SM_STK. lia.
      - lia.
      - exact SZ1.
      - intros x Hx. apply G1. apply MF2. unfold FrameA.SM_STK in Hx. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - reflexivity.
      - reflexivity.
      - unfold FrameA.SM_STK. lia.
      - exact RLO.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & M2 & EMS
                      & AGO & FKK & GR & SZ2 & MI2 & F0 & F64 & ABK & FIN1 & FIN2 & HA2 & SZF & SWF
                      & (j0 & j1 & j2 & jk & FRC)).
    subst ms'. rewrite UFA in AGO, SZ2.
    apply evtF_done. exists F. do 2 eexists.
    split; [rewrite ret_pc_c2ret0; reflexivity|]. split; [apply RF.rfull_mkR|].
    do 13 (split; [reflexivity|]).
    unfold ZC_SAVE in *.
    split.
    { intros r o Hro. specialize (SV1 r o Hro).
      pose proof (c2_saved_off r o Hro) as Ho.
      eapply cell_agree_out; [exact AGO | | lia | lia | exact SV1].
      intros x Hx. apply DJF. left. cbn in Hx. lia. }
    split.
    { eapply cell_agree_out; [exact AGO | | lia | lia | exact C0].
      intros x Hx. apply DJF. left. cbn in Hx. lia. }
    split; [exact HA2|]. split; [exact F0|]. split; [exact F64|]. split; [exact ABK|]. split; [exact FIN1|].
    split; [exact FIN2|]. split; [exact SZF|]. split; [exact SWF|].
    split; [exists j0, j1, j2, jk; exact FRC|].
    split; [exact MI2|].
    split.
    { eapply (IbRt6a.rt_cellsA_agree _ M1 M2 AGO); [| exact RTC1]. intros x Hx. apply DJF. right. lia. }
    split; [exact SZ2|].
    split.
    { intros x Hx Hout. rewrite (AGO x Hout). apply AG1. exact Hx. }
    split.
    { intros a Ha Hb. rewrite (FKK a Ha Hb). apply AG1. change (Z_to_bv 64 a) with (zw a). rewrite u_zw_small by lia.
      destruct Hb as [(b & Hin & B1 & B2) | (a' & (cls & A & n & Hin & B1 & B2) & ->)].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LBk m b AH Hin)
          as (BB1 & BB2 & BB3).
        lia.
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LBk m _ AH Hin)
          as (BB1 & BB2 & BB3).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
          in BB1, BB2, BB3.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    intros x Hx. apply GR. apply G1. exact Hx.
  Qed.
End Pre.
