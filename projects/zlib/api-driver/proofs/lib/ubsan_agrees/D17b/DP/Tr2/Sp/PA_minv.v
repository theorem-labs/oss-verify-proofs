(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_minv.v = the 11-15 D17b/DP/Sp/PA_minv.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(*                    (G2 ORIG_S, the PA_ helper library, INLINED-FRAME EDITION, DRAFT r0, NOT COMPILED): made from the lead
   tree's DP/Sp text of the same name by                       and the rules file orig/drafts/rules/<stem>            (every
   rule's count checked). The helpers were frame-light on P: V's offset (496 -> 536) and V's end (1144 -> 1184) for the
   Orig/ PSpFrame; the closing lemmas take the Orig/ MemInvPc's PCONSTS_any as a premise (          's ainv_reframeL form),
   the callers transport the band with pconsts_transport (PA_minv). Proposed in                                          ;
              decides who keeps these texts. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of A_minv.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(* [comment removed for export]




 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg F_syscalls RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_minv () := KReplay.lz_vm "##QGI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_cellsC:!swU4D17b2DP5DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXTI47Corelib4Init5Logic3and!vjY3Lib4Step8rw!v_%K!t/19Datatypes4list02I!t4Z5Cells4cell00K!skf4C45stdpp9bitvector;definitions7Z_to_bv!uF,7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z!si/!vt81C56Stdlib6ZArith6BinInt1Z3add!vLg2C!#41d9d_sched3!ssj!}p$_n!uUg1!t`W4!t]$Prelim7zlength!}aW6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!#3N72ex00I!ziA0I!},@2bv!si4!t''q!t'>3nat00C!sE;6!wd&!sF13Nat3subK!s|@2!sEA1!z>g5!u0<3app!sC,5Lists7ListDef3mapI!#3>>0K!vh73and01!#4DF1!#8bZ5FrameB!#8c&_transportC>!#:i\3Tr22Sp7PA_minv5AMinv:T!t%'sAwarm_disjoint_img!#5m;6of_natC!x%`:!uR%sizeC4!t7&9micromega;ZifyClasses7rew_iff!#7M<max!#8P?!#80=sub!tMB5mkrelC!xz77iff_sym!t,34Znat5Nat2Z7inj_iffK!}L;1!tMB6mkapp2!t1+5!t0$8PeanoNa!}<+!tQ>;inj_sub_max!sM>9is_nonne!xg=2le!sB<8max_spec!#4-8or00!s~>tI!u|5:ZM!v/,!sW$!y{$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7u<uni!t\?4ki!#3m$!tXK!sQ77EnvRing5PExpr!stF3Op2!#B'-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#713!sF31!t@A=!t@0C!y7<4find!vgE3!y[F6!~O:x01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** Block identities: what [List.NoDup (map blk_id L)] gives               *)
(* ===================================================================== *)
Lemma nodup_map_inj : forall {A B} (f : A -> B) (l : list A) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|b l' NI ND']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| | | apply IH; assumption].
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
Qed.

Lemma nodup_map_split : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y ND Hx Hy E. rewrite map_app in ND. revert ND Hx.
  induction l1 as [|a l1 IH]; intros ND Hx; [destruct Hx|]. cbn in ND. inversion ND as [|b l' NI ND']; subst.
  destruct Hx as [<-|Hx]; [| apply IH; assumption].
  apply NI. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
Qed.

Lemma bptr_eq_dec : forall p q : bptr, {p = q} + {p <> q}.
Proof. intros p q. unfold bptr, Malloc.cptr, Malloc.aptr in *. repeat decide equality. Qed.

(* ===================================================================== *)
(** ** The arm footprint                                                 *)
(* ===================================================================== *)
(** pieces of the stack/V window, the stdout FILE (AddrP.d___stdout_FILE, 232) and its buffer (AddrP.d_stdout__buf + 8, 1024), scratch payload intervals [S] *)
Definition warm (W : list (Z * Z)) (lo hi : Z) (S : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = AddrP.d___stdout_FILE /\ snd iv = AddrP.d___stdout_FILE + 232)
                          \/ (fst iv = (addr! (AddrP.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.

(** the scratch intervals lie in the payloads of the arena's three scratch blocks (the tail of [LA] past [lib_arena]) *)
Definition scr_tail (LA : list block) : list block := skipn (length LA - 3) LA.
Definition scr_ivs (LA : list block) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= blk_addr b + blk_size b.

Lemma lib_arena_scr_tail : forall LA, LA = lib_arena LA ++ scr_tail LA.
Proof. intros LA. unfold lib_arena, scr_tail. symmetry. apply firstn_skipn. Qed.
Lemma In_scr_tail : forall b LA, In b (scr_tail LA) -> In b LA.
Proof. intros b LA H. rewrite (lib_arena_scr_tail LA). apply in_or_app. right. exact H. Qed.

Lemma warm_disjoint : forall W lo hi S A n,
  warm W lo hi S -> (A + n <= lo \/ hi <= A) -> (A + n <= AddrP.d___stdout_FILE \/ AddrP.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrP.d_stdout__buf + 0x8)) \/ (addr! (AddrP.d_stdout__buf + 0x8)) + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi S A n WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. destruct (H4 _ F1); cbn in *; Lia.lia.
Qed.

Lemma warm_outside : forall W lo hi S x,
  warm W lo hi S -> (x < lo \/ hi <= x) -> ~ (AddrP.d___stdout_FILE <= x < AddrP.d___stdout_FILE + 232) -> ~ ((addr! (AddrP.d_stdout__buf + 0x8)) <= x < (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros W lo hi S x WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. pose proof (H4 _ F1); cbn in *; Lia.lia.
Qed.

Lemma warm_nil : forall lo hi S, warm [] lo hi S.  Proof. intros. constructor. Qed.
Lemma warm_cons_stk : forall l h W lo hi S, lo <= l -> h <= hi -> warm W lo hi S -> warm ((l, h) :: W) lo hi S.
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_file : forall W lo hi S, warm W lo hi S -> warm ((AddrP.d___stdout_FILE, AddrP.d___stdout_FILE + 232) :: W) lo hi S.
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_buf : forall W lo hi S, warm W lo hi S -> warm (((addr! (AddrP.d_stdout__buf + 0x8)), (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) :: W) lo hi S.
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_scr : forall iv W lo hi S, In iv S -> warm W lo hi S -> warm (iv :: W) lo hi S.
Proof. intros. constructor; [right; right; right; assumption| assumption]. Qed.

(** the window shape [presP_arm] asks of a footprint: below SPF from lo, inside V, FILE, BUF, or a scratch interval *)
Definition wpres (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp) \/ (sp + P_V_OFF <= fst iv /\ snd iv <= sp + P_V_OFF + 648)
                          \/ (fst iv = AddrP.d___stdout_FILE /\ snd iv = AddrP.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrP.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma wpres_nil : forall splo sp S, wpres splo sp S [].  Proof. intros. constructor. Qed.
Lemma wpres_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_V : forall l h splo sp S W, sp + P_V_OFF <= l -> h <= sp + P_V_OFF + 648 -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_file : forall splo sp S W, wpres splo sp S W -> wpres splo sp S ((AddrP.d___stdout_FILE, AddrP.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_buf : forall splo sp S W, wpres splo sp S W -> wpres splo sp S (((addr! (AddrP.d_stdout__buf + 0x8)), (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) :: W).
Proof. intros. constructor; [right; right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_scr : forall iv splo sp S W, In iv S -> wpres splo sp S W -> wpres splo sp S (iv :: W).
Proof. intros. constructor; [right; right; right; right; assumption| assumption]. Qed.

Lemma warm_app : forall W1 W2 lo hi S, warm W1 lo hi S -> warm W2 lo hi S -> warm (W1 ++ W2) lo hi S.
Proof. intros. apply Forall_app. auto. Qed.
Lemma warm_of_wbelow : forall W lo hi S, wbelow W lo hi -> warm W lo hi S.
Proof. intros W lo hi S H. eapply Forall_impl; [| exact H]. intros [l h] [A B]. left. cbn in *. Lia.lia. Qed.
Lemma warm_weakS : forall W lo hi S S', warm W lo hi S -> incl S S' -> warm W lo hi S'.
Proof. intros W lo hi S S' H I. eapply Forall_impl; [| exact H]. intros iv [X|[X|[X|X]]]; [left| right; left| right; right; left| right; right; right; apply I]; exact X. Qed.

(** Orig/ edition (       ): the constant band [SPF + 96, SPF + 288) rides through a footprint that avoids it *)
(*         r2 band = band A [SPF+80, SPF+264) (184 bytes, two flags) and band B, the FNV prime [SPF+272, SPF+280); the op
   spill word [SPF+264, +272) lies between them (an arm writes it), so the 11-15 single premise
   [disjoint_from W (ac_sp F + 96) 192] becomes one premise per piece. *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PCA & PCB) MU WM DJA DJB. exists af, rp. unfold PCONSTS in *. split.
  - eapply rw_cells_transport; [exact PCA| exact MU| exact WM| rewrite const_cells_size; exact DJA].
  - eapply rw_cells_transport; [exact PCB| exact MU| exact WM| exact DJB].
Qed.

Section AMinv.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation mem := (word -> option byte).

  (** the standing facts about the scratch intervals, from the heap predicate *)
  Record scr_facts (L LA : list block) (S : list (Z * Z)) : Prop := mkScrFacts {
    sf_img : forall iv, In iv S -> (AddrP.img_hi <= fst iv \/ snd iv <= AddrP.img_lo) /\ snd iv <= ATOP /\ fst iv <= snd iv /\ 0 < fst iv;
    (* against every block of [L] OUTSIDE the scratch tail *)
    sf_blk : forall iv b', In iv S -> In b' L -> ~ In b' (scr_tail LA) ->
             snd iv <= blk_addr b' \/ blk_addr b' + blk_size b' <= fst iv;
    (* against the 16-byte header of every arena block *)
    sf_hdr : forall iv b', In iv S -> In b' LA -> snd iv <= blk_addr b' \/ blk_addr b' + 16 <= fst iv }.

  Lemma scr_facts_of : forall st (LB LA LBL : list block) S m,
    RHEAP st (LB ++ LA ++ LBL) m -> scr_ivs LA S -> scr_facts (LB ++ LA ++ LBL) LA S.
  Proof.
    intros st LB LA LBL S m HP SI.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INL : forall b, In b (scr_tail LA) -> In b (LB ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tail. exact Hb. }
    constructor.
    - intros iv Hiv. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    - intros iv b' Hiv Hb' NT. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : blk_id b' <> blk_id b).
      { intros E. apply NT. rewrite <- (nodup_map_inj blk_id (LB ++ LA ++ LBL) b b' ND (INL _ Hb) Hb' (eq_sym E)). exact Hb. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb' (INL _ Hb) NE) as D. Lia.lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (bptr_eq_dec (blk_id b') (blk_id b)) as [E|NE].
      + pose proof (nodup_map_inj blk_id (LB ++ LA ++ LBL) b' b ND Hb'L (INL _ Hb) E) as ->. Lia.lia.
      + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L (INL _ Hb) NE) as D.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb'L) as (_ & _ & R3 & _). Lia.lia.
  Qed.

  Lemma nodup_mid : forall {B} (l1 l2 l3 l4 : list B), List.NoDup (l1 ++ (l2 ++ l3) ++ l4) -> List.NoDup (l2 ++ l3).
  Proof.
    intros B l1 l2 l3 l4 ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. exact ND.
  Qed.

  (** lib_arena blocks, library blocks and the caller's blocks are outside the scratch tail *)
  Lemma lib_arena_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b (lib_arena LA) -> ~ In b (scr_tail LA).
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite (lib_arena_scr_tail LA) in ND. rewrite !map_app in ND.
    pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- map_app in ND2.
    exact (nodup_map_split blk_id _ _ b b ND2 Hb Ht eq_refl).
  Qed.
  Lemma lbl_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b LBL -> ~ In b (scr_tail LA).
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite !map_app in ND. apply NoDup_app_remove_l in ND. rewrite <- map_app in ND.
    exact (nodup_map_split blk_id _ _ b b ND (In_scr_tail _ _ Ht) Hb eq_refl).
  Qed.
  Lemma lb_not_tail : forall st (LB LA LBL : list block) m b,
    RHEAP st (LB ++ LA ++ LBL) m -> In b LB -> ~ In b (scr_tail LA).
  Proof.
    intros st LB LA LBL m b HP Hb Ht. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite app_assoc, map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. rewrite <- map_app in ND.
    exact (nodup_map_split blk_id _ _ b b ND Hb (In_scr_tail _ _ Ht) eq_refl).
  Qed.

  (** the last scratch block (sc_in) against the other arena blocks of the scratch_ok decomposition *)
  Lemma scr_last_sep : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block) b,
    RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] -> In b (LA0 ++ [b4; b3; b2]) ->
    blk_addr b + blk_size b <= blk_addr b1 \/ blk_addr b1 + blk_size b1 <= blk_addr b.
  Proof.
    intros st LB LA LBL LA0 m b4 b3 b2 b1 b HP ELA Hb. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ELA' : LA = (LA0 ++ [b4; b3; b2]) ++ [b1]) by (rewrite ELA, <- app_assoc; reflexivity).
    assert (HbLA : In b LA) by (rewrite ELA'; apply in_or_app; left; exact Hb).
    assert (H1LA : In b1 LA) by (rewrite ELA'; apply in_or_app; right; left; reflexivity).
    assert (NE : blk_id b <> blk_id b1).
    { rewrite ELA' in ND. rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
      exact (nodup_map_split blk_id _ _ b b1 ND2 Hb (or_introl eq_refl)). }
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
      apply in_or_app; right; apply in_or_app; left; assumption.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports across an arm footprint                              *)
  (* ------------------------------------------------------------------ *)
  Section Transports.
    Variables (W : list (Z * Z)) (lo hi : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : mem).
    #[local] Notation L := (LB ++ LA ++ LBL) (only parsing).
    Hypothesis WA : warm W lo hi S.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.
    Let SF : scr_facts L LA S := scr_facts_of st LB LA LBL S m HP SI.

    (** a cell range in the image [AddrP.img_lo, AddrP.img_hi) clear of FILE/BUF: untouched *)
    Lemma warm_disjoint_img : forall A n, AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> 0 <= n ->
      (A + n <= AddrP.d___stdout_FILE \/ AddrP.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrP.d_stdout__buf + 0x8)) \/ (addr! (AddrP.d_stdout__buf + 0x8)) + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. eapply warm_disjoint; [exact WA| Lia.lia| exact H4| exact H5|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.
    Lemma warm_outside_img : forall x, AddrP.img_lo <= x < AddrP.img_hi -> ~ (AddrP.d___stdout_FILE <= x < AddrP.d___stdout_FILE + 232) -> ~ ((addr! (AddrP.d_stdout__buf + 0x8)) <= x < (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) -> outside W x.
    Proof.
      intros x H1 H2 H3. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. eapply warm_outside; [exact WA| Lia.lia| exact H2| exact H3|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    (** a heap block outside the scratch tail: untouched *)
    Lemma warm_disjoint_blk : forall b' A n, In b' L -> ~ In b' (scr_tail LA) ->
      blk_addr b' <= A -> A + n <= blk_addr b' + blk_size b' -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b' A n Hb' NT H1 H2 H3. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (R1 & R2 & R3 & R4 & R5).
      eapply warm_disjoint; [exact WA| Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_blk _ _ _ SF iv b' Hiv Hb' NT); Lia.lia.
    Qed.
    Lemma warm_outside_blk : forall b' x, In b' L -> ~ In b' (scr_tail LA) -> blk_addr b' <= x < blk_addr b' + blk_size b' -> outside W x.
    Proof.
      intros b' x Hb' NT Hx. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (R1 & R2 & R3 & R4 & R5).
      eapply warm_outside; [exact WA| Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_blk _ _ _ SF iv b' Hiv Hb' NT); Lia.lia.
    Qed.

    (** the arena chain: every header is clear of the footprint *)
    Lemma arena_chain_frame_arm : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
        assert (HbL : In (b', A, sz) L) by (apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
        eapply warm_disjoint; [exact WA| cbn; Lia.lia| cbn; Lia.lia| cbn; Lia.lia|].
        intros iv Hiv. destruct (sf_hdr _ _ _ SF iv (b', A, sz) Hiv (SUB _ (or_introl eq_refl))); cbn in *; Lia.lia.
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma allocinj_cells_frame_arm : forall (d : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      ltac2:(KReplay.run1z (kr_t_PA_minv ()) [] "#&yip%1p%2p%3p'2g0000g001<S10g002ES11g003FS12O3g004IS13Q11Q12g005ZS14g006bS15g007oS16p,1mf0O7g009:S1!s-$US18Q14p,1mQ!sP$:[S19g00;;S1:g00<@g00=ES1;g00=kS1<g00>IS1=Q!s%$g00>nS1>O1O1S1?O1S1@O1S1Ag00?SS1BQ!sB$2O1g00@1S1CQ1:O1O3S1DO4S1EQ17Q!tR+g00@QS1FQ15Q1BQ!sv%GO2S1HQ19Q!t`$@nS1IQ1;Q1<Q!tT'Q!tC%J!tT%KO1S1Lg00B3S1MQ10!v6%f1O4O2O1!sp%Q!sk&Lg00C@S1N!sN6!tz'O3O4!tv0Q!tq,JO1S1OO2S1P!tq+DMS1Q!t++ERS1Rg00FZS1Sg00GgS1Tg00I9S1U!tD11O2!tH24g00JBS1Vg00J\S1Wg00K<Q1AO1S1XO1S1YQ1YQ!x<$K_S1Zg00L9S1[g00LXS1\Q1Xf0O2S1]g00M8S1^g00MOS1_Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00MnO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1`Q1\Q1SQ1TQ!%aB-2O4O1S1aO2O2O3!%bV-6!%bC'NMS1bQ1`g00ORS1cQ1Xg00OoS1dg00PKS1eQ1XQ1;!%ac%fQ1aO4f0O3O2!%b?-O2i204restpB0120!tB$2Q!%gt&Q14Q15Q16p,2m'f2O7f0Q!%f51Q!%eu&!%e''Q!%eN-4!%eN7Q!%eI-4!%eIE!%e6%Q!%e1&Q1R!vY64!%du8Q1VQ!%dY&Q1ZQ1[Q1]Q1^Q!wI;5!wI%g!wI<Q!wD$Q!w?$Q1dQ!w5&fQ1g!w,9!v}1!v]M5!v]E5!v]^g!vKf6!vK%h!vKVh!vKC!zH;6!zH%!vcJ7!vcE7!zBl8!zBj9!vu%i!vuVi!vuE!uOHi!u=f:!u=%j!u=Vj!u=A!y2;:!y23!w~I;!w~j=!ug%k!ugVk!ugC!tYR>!tY%l!tYVl!tY?!w@;>!w@%!tnL@!tn%m!tnVm!tn9!tH-\Q1Xf1O2!tO?A!tO%n!tOVnO4f1!tO3!v7;B!v7%!tg-3!tgAC!zK+!tdQ!sl1D!sl$4f4!tv3g00PiS1o!t&'2m'Q1BQ!%}n,QDS1pQ1p!s:'pQ!s50!s;/?O1S1q!#@}DrQ1D!#6R/!tD$FQ1rQ!%}}$s!#7j>E!#7jDE!#7j4S1tO4S1u!tD9OO2S1v!~|HE!y@%w!#3#2S1xO4S1y!}RTF!sw%zO2S1{!xV/!wR2Q!wM?!s2+!wEF|!yRCz!~Q?S1}O2S1~O2S20O2g00QiS21!zX%Wp,1m!u0&rQ1DfAp,2MUp,2WMg00S:S22Q1rg00ThS23g00UHS24Q1D!ti$25g00VQ!|-05O2S26!v_1wO2S27O2S28O3S29!sW$eQ23Q26O1S2:g00W8S2;g00WUS2<g00X3S2=!vn1!s%+K!v;+2!&-A$2?O1S2@!sx$7O1S2A!}9%S2Bg00XP!tm$e!tv%O1Q23!tP%O1!s?$[g00Y5!tc+f1!sI$f0O1O!sO%[f1f0O3g00YR!s1$2O3i211y!w%$1i221x!s1$2Q26Q!uE$Z5S2C!sv$:O2Q28!tM$eQ2;Q2<Q2=!sl&2i231m!sa$3i241n!s1$4S2DQ2@Q2A!wv$ZO!tt%!u;'eQ1eg00[5!ue$!s%%Dg00[UQ1`!s^$!tG%@O2Q27Q2A!s7'AO2OBO<f1O4S2EQ!v:$\<S2FQ1{O1S2Gg00\aS2H!tr$3!s<$O2S2IQ2F!xL&!x3$JO1S2KQ!sN+2J!sN%Lg00]=!uW%!tV$3!|P9H!#5z%!s[$MO2S2Ng00]_S2O!&/9$^9!sk$MO2!w[';!s7'S2PQ2M!{S%7!tQ$MQ2<!sO,PQ2<O3O2O2S2Q!w5+!t\?I!t\,O2S2R!w#$Cg00^US2SO1Q1WQ2SO1g00_AS2T!yN$g00__S2U!s3'`=S2Vg00`aS2W!s;'aLS2Xg00akS2YQ2Yg00bKS2Zg00bkS2[!x6%cVS2\!tC$!{R12?!~c-2]O2S2^g00d9S2_Q!sX&rO2S2`O4g00d`S2aO7g00e@Q!tR&Q2ZO2S2bg00ebf0f2Q2Cg00fTS2cg00g4S2d!vY%!s6%Tf0f2O2Q2dO3dg00h@!vr$<f1O3O4S2ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$!wf%]!tu&ff0i287__arith!sG$8i292z1!s2$9i2:2H!s2%:i2;5cstr0!s5$;i2<4cstr!s4$<i2=3LR!sA%=Q2feQ!{3$Q2GQ2IQ2KQ2LQ2NQ2QQ!x;'Q!x6/Q!x1&Q!x+&Q2V!vN,XQ!wp$Q2ZQ!wf'h_S2g!u~$`Q!wo,>!z|%hO3S2iQ!wX,!#4^7!s%5p!s+'!s/+!#4w%j!x_'kO1!s$=S2lO2S2mO4Q2aO7Q2bQ2e!w[%!wO%!wF,!#;x%!u%,nQ2lO2f!v^%8!wB%!w<%!w3%!w'%!v|'!sg'25O2S2o!sb$!w7~e!vf&2<O2S2p!vw$h!u\F2<!uY,!uQM2<!uN$!uFbg00iBS2q!uK9!ub@!yP;p!s%4!sA2=Q!y@'!y;?!}-$s!v]+!tY@!{I%s!t\:!tG+>!t45t!#<X$u!uB$`!t<&!wu?O!wB$nQ2rO2!yx&2rQ2tO2S2v!#34%w!x6M!su%o!su&w!z^f!x9r=!x0-!s/1!~DCxO2S2y!x/Oy!tR,2>O1S2z!wd%{!wdUx!wd,xQ2zO2S2|!wd&}!wdV!su$}O2eO7O:Q1oQ1uQ20Q!#Ea6sQ1tf=!#Ea+Q22Q1sQ23Q24Q1t!v:%~!#44~2^!vN$!#8F1G!vj$30!#4?F]Q1sO2S31!vGJ31!#6U~!uA&30!za-@O1S32O2S33O3S34!uh$!#9IJsQ!sa%5!#9DUsQ2~O2S36!#9D~!#9D%pQ2_Q33!#99H32!uAKS3!sZ'2~!#3w~!#3w<!wv&!#8+Iu!u}$0!~]K35!#7C'2v!{/&8!~RR36!sj%38!v?~!v?E!#6<I{!v?U!#5v%2|!v?&9!v?VxO2Q39!#5k-yQ1~!#5k7vQ1xf9!#5k1v!#5k&xO1O1S3:!#5k~!#5k8O!#5k$;!#5kIvO2S3<!#5kJ<!#5k~!#5k&;Q!#5X$=!#5XOv!#5X%>!#5XUvQ3:O2S3?!#5X%!#3T'3:!|;~!|;?=!#3TT;!|;L>!#3T/!xp$@!|;S?!#3T%@!v?~!v?E!#3TO!v?P!#3T,!v?$A!v?VxO2Q3A!#3T%g00ifQ1YQ1}f5Q1oQ29!#c0/!#b5CwO4f5!#b50S3BO4f1!#4N7|Q3Bf0!#4N1|Q2@!#4A~!#4A%!#48$|O2S3C!#46I!sS$D!#46JD!#46~!#46&C!#R[&@O2S3EO3S3F!#4AO|!sa&GQ2lO2S3H!uUKH!#Bc~!#Bc&E!#BcH!u9%I!u1KI!~l~!~l=F!#6,TC!~lLG!#6,/|O2O2S3J!v/KJ!v/~!v/C!#5uO!v/P!#5u,!v/&K!v/KKeO7O:O4!s$'!#x::EO7ei2>2A4pB012>i2?2LR!s2$?!#kv$n21110!s#$12!s/&i2@1H!sK$@!#q#$!sQ'0!sQ-122000!sL%i2A2A3!s2$A!sR7!s/%!sR'B2A!#r#$B!tQ=!sR'C2A1!s2$C!s~ED1d!s1$Do").
Qed.

    Lemma stdout_ptr_cells_frame_arm : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
    Qed.

    Lemma prelro_cells0_frame_arm : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU.
      unfold wz. rewrite unsigned_lit by Lia.lia. apply warm_outside_img; Lia.lia.
    Qed.

    Lemma errno_frame_arm : forall errv, rw_cells psegs m RERRNO [C4 errv] -> rw_cells psegs m' RERRNO [C4 errv].
    Proof. intros errv ERR. unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia]. Qed.

    Lemma ssp_cells_frame_arm : forall can, ssp_cells m can -> ssp_cells m' can.
    Proof.
      intros can SS. unfold ssp_cells, got_ssp, ssp_guard in *. destruct SS as [G1 G2]. split.
      - eapply rw_cells_transport; [exact G1| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
      - eapply rw_cells_transport; [exact G2| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia].
    Qed.

    Lemma statics_ptrs_frame_arm : forall cs, rw_cells psegs m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 ->
      rw_cells psegs m' (PDSL_STATICS + 8) cs.
    Proof. intros cs SC SZ. unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SC| exact MU| exact WM| apply warm_disjoint_img; cbn; Lia.lia]. Qed.

    Lemma rauxv_ok_frame_arm : forall ab, hi <= ab -> rauxv_ok m ab -> rauxv_ok m' ab.
    Proof.
      intros ab AB AUX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof CE as CE'.
      assert (AA : ATOP <= ab) by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X |- *. unfold RAUXV_CELL.
      destruct X as [X|[X|[X|X]]]; [Lia.lia| Lia.lia| Lia.lia|]. destruct (sf_img _ _ _ SF _ X) as (X1 & X2 & X3 & X4). cbn in *. Lia.lia.
    Qed.

    (** bytes inside a caller / library / lib_arena block *)
    Lemma bytes_at_blk_frame_arm : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A ->
      A + zlength bs <= blk_addr b + blk_size b -> bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb NT H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply warm_disjoint_blk; [exact Hb| exact NT| exact H1| unfold zlength in H2; Lia.lia| Lia.lia].
    Qed.

    Lemma RHEAP_frame_arm : RHEAP st L m'.
    Proof.
      pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn.
      destruct X as [X|[X|[X|X]]]; [left; Lia.lia| right; left; Lia.lia| right; left; Lia.lia|].
      right; right. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists b. split; [| cbn in *; Lia.lia].
      apply in_or_app. right. apply in_or_app. left. apply In_scr_tail. exact Hb.
    Qed.

    (** the library representation: LBL, lib_arena and the statics are clear of the footprint *)
    Lemma librep_frame_arm : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
      destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Ha]].
      - assert (HbL : In b L) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by Lia.lia. eapply warm_outside_blk; [exact HbL| eapply lbl_not_tail; [exact HP| exact Hb]| exact Hr].
      - assert (HbL : In b L) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & _ & R4 & _).
        rewrite wa_unsigned by Lia.lia. eapply warm_outside_blk; [exact HbL| eapply lib_arena_not_tail; [exact HP| exact Hb]| exact Hr].
      - unfold PLIB_W_LO, PLIB_W_HI in Ha. rewrite wa_unsigned by Lia.lia. apply warm_outside_img; Lia.lia.
    Qed.
  End Transports.

  (* ------------------------------------------------------------------ *)
  (** ** closing [MemInvPc] after an arm                                  *)
  (* ------------------------------------------------------------------ *)
  (** the scratch layer is re-established by the CALLER (it knows which of the three payloads it wrote): hypothesis [SCR'] *)
  Lemma minvc_close_arm : forall F (d d' : DS) st st' m m' W S (c c' : vmc) LA LBL errv,
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    pactx_ok F -> PCONSTS_any F m' ->   (* Orig/: the band, from the caller (pconsts_transport) *)
    (* the arm *)
    munch W m m' -> wmono psegs m m' -> warm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S -> scr_ivs LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    scratch_ok m' d' LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' W S c c' LA LBL errv V REL WF CH HP LR ALLOCINJ PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK BAND' MU WM WA SI MI' ST' SO' HEQ SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    #[local] Ltac side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].   (* Orig/ *)
    split. { rewrite EAR, EA. eapply (arena_chain_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [intros b Hb; exact Hb| exact CH]. }
    split; [exact SCR'|].
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply (RHEAP_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply (allocinj_cells_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact ALLOCINJ. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_blk_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM;
               first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; Lia.lia)]. }
    split. { rewrite EC. eapply (bytes_at_blk_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM;
               first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; Lia.lia)]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply (errno_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact ERR. }
    split. { eapply (stdout_ptr_cells_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact UP. }
    split. { eapply (prelro_cells0_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact UR. }
    split; [exact MI'|]. split; [exact ST'|].
    eapply (rauxv_ok_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM; [Lia.lia| exact AUX].
  Qed.


  (** [presP F (winVP F)] from an arm footprint whose stack pieces lie below SPF or inside V *)
  Lemma presP_arm : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    wpres (ac_lo F) (ac_sp F) S W -> scr_ivs LA S ->
    presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + P_V_OFF <= x < ac_sp F + P_V_OFF + 648))) ->
                  ~ (AddrP.d___stdout_FILE <= x < AddrP.d___stdout_FILE + 232) -> ~ ((addr! (AddrP.d_stdout__buf + 0x8)) <= x < (addr! (AddrP.d_stdout__buf + 0x8)) + 1024) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H2 H3 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|F1]]]]; try Lia.lia. pose proof (H4 _ F1). cbn in *. Lia.lia. }
    unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF, wpres, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [Lia.lia| Lia.lia| Lia.lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
    - unfold ralloc_static in NU. apply OUT; [Lia.lia| Lia.lia| Lia.lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  Qed.
End AMinv.
