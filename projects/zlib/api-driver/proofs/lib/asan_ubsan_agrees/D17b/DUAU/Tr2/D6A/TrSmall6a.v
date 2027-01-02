(*                      (                  helper line;                          ): D17b/DUAU/Tr2/D6A/TrSmall6a.v, the AU port by the 11-15 Both route: the Both text D17b/Both/D6A/TrSmall6a.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: the .got read (l.185-186) and the symex register values: the 11-15 literals the 11-15 .got slot / the 11-15 shadow-base variable -> AddrAU.a___asan_memcpy_2 (= ShadowA.A_SHGOT) / AddrAU.d___asan_shadow_memory_dynamic_address (= ShadowA.A_SHVAR), as shbase_cells gives them on the AU image. Speed edits (proof only): speedfix_d6a keep_arith (           ), the open-assert form of its two runs (       L1SymSplitE1) and their per-conjunct cut step; each marked inline by a `               ` comment. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 b6e567db3420e69ff138a6c5a1214563 *)
(* b4 (seat of             ) DRAFT, UNBUILT: the both twin (the msteps form), made by                        The comments below are the ASan text's. In the both image _tr_flush_bits is `j bi_flush` (both-patched.dis l.129403) and bi_flush (l.129406-      ) is the body: a 16-byte frame that saves ra; UBSan's checks first (S <> 0, S aligned; then for each put_byte: no wrap of pending_buf + pending, a non-null base, a non-null result; for bi_valid - 8: no signed wrap), each ending at the `unimp` l.129533 when it fails. Three runs as in the ASan text: bi_valid = 16 (20 branches, none taken), 8 <= bi_valid < 16 (16 branches, the fourth taken), bi_valid < 8 (5 branches, the last two taken). The reads are the paths' FIRST reads in order (                ;                                         ); the two raw addresses are the both module's a___asan_memcpy_2 and d___asan_shadow_memory_dynamic_address. One closer differs from the ASan text's: bi_valid - 8 is a 32-bit add here (l.129525), so its goal needs szwrap_small. *)
(*                    (ASan deflate kit): _tr_flush_bits on the dsl ASan image, proving TrApi6a.tr_flush_bits_run6a.
   D6U/TrSmall6u's walk, re-run on the ASan code (AddrAU.f__tr_flush_bits, 560 bytes): bi_flush is inlined, the
   function saves ra in a 16-byte frame, and every load and store of the state and the pending buffer is preceded by
   a shadow check (shadow base from the .got slot; each check's byte is 0 over shz0, so no check reaches a report).
   The checks' reads close by ShadowSym.sh_rd (symex's read hook). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   (*                       's open-assert form of symex, qualified only *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* a shadow check's read: the byte over an shz0 range is 0 (local: no effect on files that load this one) *)
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma cell2_hi_a : forall segs m a v,
  cell segs m a 2 v -> 0 <= v < 65536 -> 0 <= a -> a + 2 <= 2 ^ 64 ->
  exists bs, rdn segs m (zw (a + 1)) 1 = Some bs /\ bytes_le_to_Z bs = v / 256.
Proof.
  intros segs m a v Hc Hv Ha Ha2. unfold cell in Hc.
  pose proof (rdn_skipn segs m 2 (zw a) _ 1 Hc ltac:(lia)) as H1. cbn [skipn Z_to_le_bytes Nat.sub] in H1.
  replace (a + 1) with (a + Z.of_nat 1) by lia. rewrite zw_add_nat.
  exists [Z_to_bv 8 (Z.shiftr v 8)]. split; [exact H1|]. rewrite bytes_le_single, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8%N) with 256.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. rewrite Z.mod_small; [reflexivity|].
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma w8_land255_a : forall b, wrap8 (Z.land b 255) = wrap8 b.
Proof. intros b. unfold wrap8. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.

Lemma w8_hi16_a : forall b, 0 <= b < 65536 -> wrap8 (Z.shiftr (wrap16 b) 8) = wrap8 (b / 256).
Proof.
  intros b Hb. rewrite wrap16_mod', (Z.mod_small b) by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma shr8_div_a : forall b, 0 <= b -> Z.shiftr b 8 = b / 256.
Proof. intros b Hb. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Section WalkFB.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HBR0 : BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_flush_bits ds) <= PBL.
Hypothesis HUB : UBT S p.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HSP : shz0 s6a_segs mem PB PBL.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HAP : amem_rng PB PBL.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : call_frame F mem S PB PBL sp FB_FRAME6a.
Hypothesis HSPH : HIGHMEM_LO + FB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.

Definition bCA : cfg := CFG [] [] [EVar 1%nat] [] [].
Definition VBA : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17); (37%nat, 2 ^ 63)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ] ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(*                (proof only): the open-assert step of       's L1SymSplitE1 (placed): run_open = run with l1sx_open (symex, its five asserts left open); scm = run's own closer match, applied per assert *)
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    L1SymSplitE1.l1sx_open s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

(* BR across this walk's stores: U's br_fwd, plus the frame store (sd ra, 8(sp)) *)
Local Ltac br_fwdA HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdA HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ + -8 =>
              pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                            ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE in *; lia)
                            ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; intros x Hx;
                                  match goal with Hs : sub_franges F _ 16 |- _ => apply Hs end; lia)) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac br_finishA Hms P1 Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwdA HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | ]
      end
  end.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

Theorem tr_flush_bits_runA : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m',
    msteps s6a_segs (mkst regs ((waddr! AddrAU.f__tr_flush_bits) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (tr_flush_bits ds)
    /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (cell2_hi_a _ _ _ _ C5936 ltac:(lia) ltac:(lia) ltac:(lia)) as Rhi.
  replace (S + 5936 + 1) with (S + 5937) in Rhi by lia.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  (* the shadow facts as sh_rd and symex read them *)
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  (* symex reads the .got slot and the shadow-base variable at 0 + addr, and the fields as rdn facts *)
  (*           AU retarget (by hand; the 11-15 literals are not symbol starts, so retarget_r5 left them): the .got slot
     ShadowA.A_SHGOT = AddrAU.a___asan_memcpy_2 and the shadow-base variable ShadowA.A_SHVAR =
     AddrAU.d___asan_shadow_memory_dynamic_address of the AU image, as shbase_cells gives them *)
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  assert (Hlo : 0 <= bb mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hhi : 0 <= bb / 256 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold tr_flush_bits in *.
  destruct (Z.eq_dec bv 16) as [C1|C1].
  - pose proof Hroom as HR'. rewrite bi_flush_eq16 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
    run_open 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false; false; false; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RVal (ELit 0); RFresh; RVal (ELit 0)]
        [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] [bb / 256].
    (*                 the five open asserts, one sentence each *)
    (*                step 2 (       cut form): 16 conjunct goals 5..20, 3 range sentences,       max 0.47 s *)
    5: L1SymSplitE1.l1sx_cut_sok.
    14-20: (L1SymSplitE1.l1sx_go; scm).
    10-13: (L1SymSplitE1.l1sx_go; scm).
    5-9: (L1SymSplitE1.l1sx_go; scm).
    4: (L1SymSplitE1.l1sx_ob_fb; scm).
    3: (L1SymSplitE1.l1sx_ob_vb; scm).
    2: (L1SymSplitE1.l1sx_ob_pins; scm).
    (*                step 2 (       cut form): 55 conjunct goals 1..55, 7 range sentences,       max 0.48 s *)
    1: L1SymSplitE1.l1sx_cut_sc.
    48-55: (L1SymSplitE1.l1sx_go; scm).
    45-47: (L1SymSplitE1.l1sx_go; scm).
    35-44: (L1SymSplitE1.l1sx_go; scm).
    29-34: (L1SymSplitE1.l1sx_go; scm).
    25-28: (L1SymSplitE1.l1sx_go; scm).
    15-24: (L1SymSplitE1.l1sx_go; scm).
    1-14: (L1SymSplitE1.l1sx_go; scm).
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    + f_equal; [f_equal; [lia | symmetry; apply w8_land255_a] | lia | symmetry; apply w8_hi16_a; lia].
    + lia.
    + reflexivity.
    + reflexivity.
  - destruct (Z_le_gt_dec 8 bv) as [C2|C2].
    + pose proof Hroom as HR'. rewrite bi_flush_eq8 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
      run_open 120%nat [false; false; false; true; false; false; false; false; false; false; false; false; false; false;
                   false; false]
          [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RVal (ELit 0); RFresh]
          [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] [bb / 256].
      (*                 the five open asserts, one sentence each *)
      (*                step 2 (       cut form): 14 conjunct goals 5..18, 2 range sentences,       max 0.28 s *)
      5: L1SymSplitE1.l1sx_cut_sok.
      12-18: (L1SymSplitE1.l1sx_go; scm).
      5-11: (L1SymSplitE1.l1sx_go; scm).
      4: (L1SymSplitE1.l1sx_ob_fb; scm).
      3: (L1SymSplitE1.l1sx_ob_vb; scm).
      2: (L1SymSplitE1.l1sx_ob_pins; scm).
      (*                step 2 (       cut form): 43 conjunct goals 1..43, 4 range sentences,       max 0.35 s *)
      1: L1SymSplitE1.l1sx_cut_sc.
      37-43: (L1SymSplitE1.l1sx_go; scm).
      29-36: (L1SymSplitE1.l1sx_go; scm).
      19-28: (L1SymSplitE1.l1sx_go; scm).
      1-18: (L1SymSplitE1.l1sx_go; scm).
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      * f_equal. lia.
      * reflexivity.
      * rewrite shr8_div_a by lia. apply Z.mod_small. lia.
      * rewrite szwrap_small by lia. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_self.
      run 120%nat [false; false; false; true; true]
          [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36)]
          [(10, EVar 32); (2, EVar 37)] [S; 0; pend; bb; bv; sp] NoVals.
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [reflexivity | reg_frame].
Qed.

End WalkFB.

Theorem tr_flush_bits_run6a_ok : tr_flush_bits_run6a.
Proof.
  unfold tr_flush_bits_run6a, A6A_TR_FLUSH_BITS.
  intros F mem0 mem S p PBL ds ra regs sp HL Hret HB HI HR HU HSB HSS HSP HAS HAP HPBL HCF HSPH HSP47 P10 P1 P2.
  replace (zw AddrAU.f__tr_flush_bits) with ((waddr! AddrAU.f__tr_flush_bits) : word) by (apply bv_eq; reflexivity).
  exact (tr_flush_bits_runA F mem0 mem S p PBL ds ra sp Hret HL HB HI HR HU HSB HSS HSP HAS HAP HPBL HCF HSPH HSP47
           regs P10 P1 P2).
Qed.

End FXG.
