(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {'COMMENT-ADDR': 3}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                  , a MIDDLE text (no machine step of its own: it stands on                            and the
   stack-malloc contract). WHAT CHANGES AGAINST THE TEMPLATE: the Requires of bound texts take `.Both.`; inflate's save
   area is 672 bytes (the template's 640: IA_SAVE; every `SP - 640` / `640` of this text was the save area); the image's
   footprint is `rng RNG (11-15 addr) (11-15 addr)` (template (11-15 addr)); the continuation gets flush in s3: `getr R 19 = x11`
   (the template: s6, `getr R 22 = x11`), as the both InflA_En1a.ia_en0 gives it. The stack window 17152 is the
   template's number, unchanged. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallE.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 shared top (g-residue,           ): the call's entry up to __asan_stack_malloc_0's return,
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   in the CPS form of       's A_dnoteA.dn_entryA: inflate's prologue (InflA_En1a.ia_en0) to the call of
   __asan_stack_malloc_0 (a0 = 64), mmap-port's FrameOccA.stack_malloc_occ6a (a Section hypothesis: a free class-0
   slot gives a fake frame F), back at en_SMRET with a0 = F and the heap predicate holding F. The prologue's 672-byte
   save area is client stack, so the heap predicate crosses it by AI_frame.
   r2 (KEEP,          ): the continuation also takes FrameA.fk_keep LB m m' (smocc_post's, across the save area,
   which lies above ATOP, so above every block (AI_block_bounds) and every fake frame's shadow). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst MState Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_LenTaba.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** a footprint run between two full register files, then evtF from the second *)
Lemma evtF_mstepsF_mkR : forall segs RNG (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word) (fc : bv 32)
    (m m' ro : mem) (R' : bvmap 5 word),
  rfull R -> mstepsF segs RNG (MS R F pc fc None m ro) (MS R' F pc' fc None m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     evtF segs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                              x27 x28 x29 x30 x31) F pc' fc None m' ro)) ->
  evtF segs RNG Q (MS R F pc fc None m ro).
Proof.
  intros segs RNG Q R F pc pc' fc m m' ro R' HR HS K.
  pose proof (msteps_rfull segs _ _ (mstepsF_msteps segs RNG _ _ HS) HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  subst R'. destruct (K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl) as (ms'' & HS2 & HQ).
  exists ms''. split; [eapply mstepsF_trans; [exact HS | exact HS2] | exact HQ].
Qed.

(** an agreement off a list of ranges is a munch of those ranges *)
Lemma munch_of_agree : forall (lo n : Z) (m m' : mem), agree_out [(lo, n)] m m' -> munch [(lo, lo + n)] m m'.
Proof. intros lo n m m' H x Hx. apply H. cbn [outside] in Hx. cbn [in_franges]. lia. Qed.

Section InfE.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.

  (** A_INFLATE -> __asan_stack_malloc_0 -> en_SMRET: the save area written, a class-0 fake frame F *)
  Lemma inf_entryA : forall (Q : machine_state -> Prop) (m : mem) L RNG st LB (SP lo : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    let R0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 SP) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 17152 <= SP -> SP mod 16 = 0 -> SP < 2 ^ 47 ->
    SP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    bv_unsigned x10 < 2 ^ 63 -> bv_unsigned x11 <= 6 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP 17152 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : mem) (F : Z) (R : bvmap 5 word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.rfull R ->
       (* the both image (A2           ): ra (x1) = en_SMRET, flush in s3 (x19) (Both/J6A/InflA_En1a.ia_en0: `mv s3,a1`);
          the template had flush in s6 (x22) *)
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA SP) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA SP) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = x10 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = x11 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = x3 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
       (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (SP - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(SP - 672, 672)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) m m' ->
       (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo SP ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA SP) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK ->
       0 < F -> F mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F (F + 64) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F ->
       F + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
       AHEAPa L RNG st (FKBo 0 F :: LB) m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F 64 ->
       (exists (j0 j1 j2 : word) (jk : list byte),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' F [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 jk;
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F))]) ->
       (* r2 (KEEP,          ): the live blocks and their fake frames' shadow kept (smocc_post's fk_keep, across the
          save area too) *)
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R FRG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R0 FRG (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q m L RNG st LB SP lo x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 FRG fc R0 LOI LOA LOW SP16 SPH STOP X10 X11 ST MI RT HA SZ SMF RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (bv_unsigned_in_range 64 x10) as U10. pose proof (bv_unsigned_in_range 64 x11) as U11.
    unfold bv_modulus in U10, U11.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m HA)
      as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    (* the save area is mapped and in the footprint *)
    assert (WF : forall x : word, SP - 672 <= bv_unsigned x < SP -> m x <> None).
    { intros x Hx. destruct ST as (_ & _ & STa). destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
      unfold Mem.wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb. rewrite ref_mrd_overlay in Hb by lia.
      rewrite Hb. discriminate. }
    assert (Rf : rng RNG (SP - 672) 672) by (apply (rng_sub RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo));
                                             [exact RSTK | lia | lia]).
    destruct (@ia_en0 (mkFP FRG fc) m R0 SP (bv_unsigned x10) (bv_unsigned x11) RNG ltac:(reflexivity)
                ltac:(unfold zw; rewrite Z_to_bv_bv_unsigned; reflexivity)
                ltac:(unfold zw; rewrite Z_to_bv_bv_unsigned; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) RT WF Rf RIMG)
      as (R1 & M1 & MS1 & B1 & B2 & B8 & B9 & B10 & B18 & B19 & B21 & Fr1 & AG1 & GR1 & SV1).
    refine (evtF_mstepsF_mkR psegs RNG Q R0 FRG (Z_to_bv 64 AddrAU.f_inflate) (zw en_SM) fc m M1 (seg_rom psegs) R1
              ltac:(apply rfull_mkR) MS1 _).
    intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
      y30 y31 ER1. subst R1.
    destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
                y25 y26 y27 y28 y29 y30 y31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    pose proof (Fr1 3%bv eq_refl) as F3. pose proof (Fr1 4%bv eq_refl) as F4.
    rewrite g1 in B1. rewrite g2 in B2. rewrite g8 in B8. rewrite g9 in B9. rewrite g10 in B10. rewrite g18 in B18.
    rewrite g19 in B19. rewrite g21 in B21. rewrite g3 in F3. rewrite g4 in F4.
    change (getr R0 3) with x3 in F3. change (getr R0 4) with (Z_to_bv 64 RATP_A) in F4.
    subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y21.
    (* what the prologue left: the image cells, the heap, mem_inv *)
    assert (DJ0 : disj_franges [(SP - 672, 672)] 0 AddrAU.img_hi) by (intros x Hx Hin; cbn [in_franges] in Hin; lia).
    pose proof (rt_cellsA_agree _ _ _ AG1 DJ0 RT) as RT1.
    pose proof RT1 as (SB1 & UAR1 & _).
    assert (MU1 : munch [(SP - 672, SP)] m M1).
    { pose proof (munch_of_agree (SP - 672) 672 m M1 AG1) as X. replace (SP - 672 + 672) with SP in X by lia. exact X. }
    assert (WM1 : wmono psegs m M1) by exact (BridgeKit.mem_grows_wmono psegs m M1 GR1).
    assert (HA1 : AHEAPa L RNG st LB M1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m M1 [(SP - 672, SP)] HA MU1
                WM1 _).
      constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (MI1 : Mem.mem_inv psegs M1).
    { apply (BridgeKit.mem_inv_window psegs [(SP - 672, SP)] m M1 MI MU1). intros x Hx. cbn [outside] in Hx.
      destruct ST as (_ & _ & STa). destruct (STa (bv_unsigned x) ltac:(lia)) as (Wv & _).
      unfold Mem.wa in Wv. rewrite (Z_to_bv_bv_unsigned x) in Wv. exact Wv. }
    eapply evtF_cut.
    { eapply (HSM0 L RNG st LB M1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 64 lo);
        unfold zw; rewrite ?MState.unsigned_lit by lia; try reflexivity.
      - left; reflexivity.
      - exact HA1.
      - exact UAR1.
      - exact SB1.
      - exact MI1.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - (* the stack window's shadow: a sub-window of SZ, untouched by the save area *)
        unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegs m (fa_ofA SP - 4096) 4096).
        { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenTaba.shz0_sub m (SP - 17152) 17152 (fa_ofA SP - 4096) 4096
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ). }
        eapply (shz0_agree psegs _ m M1 _ _ AG1); [| exact W1].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        unfold shadow_of, SHB, nshz in Hy. rewrite !Z.shiftr_div_pow2 in Hy by lia. change (2 ^ 3) with 8 in Hy.
        clear - Hy Hin Fa1 Fa2 LOW LOA ALO SPH. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK in Hx. apply GR1.
        destruct ST as (_ & _ & STa). destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold Mem.wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb. rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact SMF. }
    intros ms' POST.
    destruct POST as (F0 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & FP & F64 & ABK & FIN1 & FIN2 & HA' & SZF & SWF
                      & (j0 & j1 & j2 & jk & FRC)).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    change (ret_pc (zw en_SMRET)) with (ret_pc (Z_to_bv 64 en_SMRET)).
    rewrite (ret_pc_even en_SMRET) by (unfold en_SMRET; first [lia | reflexivity]).
    rewrite ?MState.unsigned_lit in AGO, SZ' by lia.
    (* the stack-malloc call's ranges miss the image, the save area and the stack above the window *)
    assert (DJ : forall x, (0 <= x < AddrAU.img_hi \/ fa_ofA SP <= x < SP) ->
              ~ in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L
                            ++ stk_out (fa_ofA SP) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK) x).
    { intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out stk_out app in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - Hx AF1 AF2 Fa1 Fa2 LOW LOA ALO SPH LOI.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    assert (Rt' : RtCellsA.rt_cellsA m').
    { apply (rt_cellsA_agree _ _ _ AGO); [| exact RT1]. intros x Hx. apply DJ. left. lia. }
    assert (E18 : zw (bv_unsigned x10) = x10) by (unfold zw; apply Z_to_bv_bv_unsigned).
    assert (E21 : zw (bv_unsigned x11) = x11) by (unfold zw; apply Z_to_bv_bv_unsigned).
    rewrite E18, E21.
    apply (K m' F0 _ ltac:(apply rfull_mkR)); try reflexivity.
    - (* the saved registers, carried over stack_malloc's ranges *)
      intros r o Hin. pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE in *.
      apply (cell_agree_out _ _ _ _ _ _ _ AGO); [| lia | lia | exact (SV1 r o Hin)].
      intros y Hy. apply DJ. right. cbn in Hy. lia.
    - (* the two changes together *)
      intros x Hx. rewrite (AGO x); [apply AG1|].
      + intros Hin. apply Hx. cbn [app in_franges] in Hin |- *. destruct Hin as [Hin|[]]. left. exact Hin.
      + intros Hin. apply Hx. cbn [app in_franges]. right. exact Hin.
    - intros x Hx. apply GR, GR1, Hx.
    - exact MI'.
    - exact Rt'.
    - (* the stack below sp is still mapped: it only grew *)
      destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite Mem.wa_unsigned by lia; lia).
      assert (NN : m' (Mem.wa a) <> None) by (apply GR, GR1; rewrite Hb; discriminate).
      rewrite ref_wview_overlay by (rewrite Mem.wa_unsigned by lia; lia).
      split; [exact NN|]. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
      destruct (m' (Mem.wa a)) as [b'|]; [exists b'; reflexivity | contradiction].
    - exact SZ'.
    - exact FP.
    - exact F64.
    - exact ABK.
    - exact FIN1.
    - exact FIN2.
    - exact HA'.
    - exact SZF.
    - exact SWF.
    - exists j0, j1, j2, jk. exact FRC.
    - (* the save area [SP - 672, SP) lies above ATOP: no live block and no fake frame's shadow there *)
      intros a Ha HB. rewrite (FKK a Ha HB). apply AG1.
      rewrite MState.unsigned_lit by lia. cbn [in_franges]. intros [Hin|[]].
      destruct HB as [(b & Hb & Hab)|(a' & (cls & A & n & Hin' & HA2) & Ea)].
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m b HA Hb)
          as (_ & _ & B3).
        clear - B3 Hab Hin LOA LOW. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m _ HA Hin')
          as (B1 & _ & B3).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
          in B1, B3.
        subst a. unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        clear - B3 HA2 Hin LOA LOW ALO. Z.div_mod_to_equations. lia.
  Qed.
End InfE.
