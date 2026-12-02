(*                                (                            ;                       assignment,           writer list; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/D6A/TrSmallF6a.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/D6A/TrSmallF6a.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Dis compare (                 ):
   every function this text walks is EQUAL up to addresses on the AU r2 pin and the 11-15 Both 17b asan-ubsan build (same size
   and instruction count; the differing instructions are PC-relative pairs forming the same objects). Proves
   TrSmallApiF6a.tr_flush_bits_run6aF (the premise ZdPrimeA4 takes; ZdPrimeA5 closes it). port_r4: no WARN / NAME / GONE line;
   retarget_r5: no image literal. Hand edits after the port (by hand;                     , counts asserted;     decimal 11-15 literals retarget_r5 leaves): 1 x rng RNG 65536         -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo); 1 x (zw (0 +       )) 8 = Some (Z_to_le_bytes 8       ) -> (zw (0 + AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAU.d___asan_shadow_memory_dynamic_address); 1 x (zw (0 +       )) 8 = Some (Z_to_le_bytes 8 2147450880) -> (zw (0 + AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880); 3 x RVal (ELit       ) -> RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address). Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 0104242fd896c48a611e1cf072ede292 *)
(* b4 (seat of             ) DRAFT, UNBUILT: the both twin (the footprint form), made by                        The comments below are the ASan text's. In the both image _tr_flush_bits is `j bi_flush` (both-patched.dis l.129403) and bi_flush (l.129406-      ) is the body: a 16-byte frame that saves ra; UBSan's checks first (S <> 0, S aligned; then for each put_byte: no wrap of pending_buf + pending, a non-null base, a non-null result; for bi_valid - 8: no signed wrap), each ending at the `unimp` l.129533 when it fails. Three runs as in the ASan text: bi_valid = 16 (20 branches, none taken), 8 <= bi_valid < 16 (16 branches, the fourth taken), bi_valid < 8 (5 branches, the last two taken). The reads are the paths' FIRST reads in order (                ;                                         ); the two raw addresses are the both module's a___asan_memcpy_2 and d___asan_shadow_memory_dynamic_address. One closer differs from the ASan text's: bi_valid - 8 is a 32-bit add here (l.129525), so its goal needs szwrap_small. *)
(*                    (ASan deflate kit): _tr_flush_bits on the dsl ASan image in the footprint form, proving
   TrSmallApiF6a.tr_flush_bits_run6aF. TrSmall6a's walk (bi_flush inlined, a 16-byte frame that saves ra, a shadow
   check before every load and store of the state and the pending buffer) re-run through E1/SymEx2F's symexF, with
   TrAlign6a's footprint hook: each access is placed in one of the caller's rng facts by its address shape. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   (*                             's open-assert form of symexF (placed, statement-free, image-free), qualified only *)
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local] in a new text (   ; hand edit) *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section WalkFBF.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z) (RNG : footprint).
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
Hypothesis HRI : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Hypothesis HRF : rng RNG (sp - FB_FRAME6a) FB_FRAME6a.
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HRP : rng RNG PB PBL.
Hypothesis HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)).

Lemma HRF' : rng RNG (sp - 16) 16.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB' & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.

(*                   (proof only),            's speedfix as          's AU TrSmall6a carries it: keep only the
   Z-arithmetic facts before a whole-context Z.div_mod_to_equations; the 11-15 tactics stay as the fallback *)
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
(* each access of the walk, in its object's rng fact (TrAlign6a's hook) *)
Local Ltac div_lia0 :=
  first [ (keep_arith; repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ HRPd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(*                   (proof only): run_open = run with SymSplitF6a.symF_open (symexF, its six asserts scs / pins / vb / fb
   / rg / accs left open as goals 1-6); scm = run's own closer match, applied per assert (         's AU TrSmall6a form) *)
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
    SymSplitF6a.symF_open s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

(* BR across this walk's stores: TrSmall6a's br_fwdA *)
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
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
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

Theorem tr_flush_bits_runAF : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_bits) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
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
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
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
    (*                    the six open asserts, one sentence each, last goal first *)
    (* acc, sok and sc were 3.3 / 3.3 / 7.9 s u as one sentence each: their cut forms (each conjunct a tagged goal, in
       front of the main goal), then symF_go on six goals per sentence (count-free: symF_go fails on an untagged goal,
       a range past the last goal fails and try skips it;                     ) *)
    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: (SymSplitF6a.symF_ob_fb; scm).
    3: (SymSplitF6a.symF_ob_vb; scm).
    2: (SymSplitF6a.symF_ob_pins; scm).
    1: SymSplitF6a.symF_cut_sc.
    (*                   (      z42): 55 sc / 16 sok / 28 acc conjunct goals (1-55 / 56-71 / 72-99), the main goal 100; ranges last first *)
    93-99: (SymSplitF6a.symF_go; scm).
    86-92: (SymSplitF6a.symF_go; scm).
    79-85: (SymSplitF6a.symF_go; scm).
    72-78: (SymSplitF6a.symF_go; scm).
    66-71: (SymSplitF6a.symF_go; scm).
    61-65: (SymSplitF6a.symF_go; scm).
    56-60: (SymSplitF6a.symF_go; scm).
    48-55: (SymSplitF6a.symF_go; scm).
    40-47: (SymSplitF6a.symF_go; scm).
    32-39: (SymSplitF6a.symF_go; scm).
    24-31: (SymSplitF6a.symF_go; scm).
    16-23: (SymSplitF6a.symF_go; scm).
    8-15: (SymSplitF6a.symF_go; scm).
    1-7: (SymSplitF6a.symF_go; scm).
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
      (*                    the six open asserts, one sentence each, last goal first *)
      (* sok and sc were 2.1 / 4.6 s u as one sentence each: their cut forms, then symF_go six goals per sentence *)
      6: (SymSplitF6a.symF_ob_acc; scm).
      5: SymSplitF6a.symF_cut_sok.
      4: (SymSplitF6a.symF_ob_fb; scm).
      3: (SymSplitF6a.symF_ob_vb; scm).
      2: (SymSplitF6a.symF_ob_pins; scm).
      1: SymSplitF6a.symF_cut_sc.
      (*                   (      z42): 43 sc / 14 sok conjunct goals (1-43 / 44-57), the main goal 58; ranges last first *)
      51-57: (SymSplitF6a.symF_go; scm).
      44-50: (SymSplitF6a.symF_go; scm).
      36-43: (SymSplitF6a.symF_go; scm).
      28-35: (SymSplitF6a.symF_go; scm).
      20-27: (SymSplitF6a.symF_go; scm).
      12-19: (SymSplitF6a.symF_go; scm).
      6-11: (SymSplitF6a.symF_go; scm).
      1-5: (SymSplitF6a.symF_go; scm).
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

End WalkFBF.

Theorem tr_flush_bits_run6aF_ok : tr_flush_bits_run6aF.
Proof.
  unfold tr_flush_bits_run6aF, A6A_TR_FLUSH_BITS. intros.
  replace (zw AddrAU.f__tr_flush_bits) with ((waddr! AddrAU.f__tr_flush_bits) : word) by (apply bv_eq; reflexivity).
  eapply tr_flush_bits_runAF; eassumption.
Qed.

End FXG.
