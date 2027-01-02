(*                             for        (          , claim                 ): D17b/DU/Tr2/Sp/PA_minv.v =       's D17b/DP/Tr2/Sp/PA_minv.v (md5             ) carried to the r2 UBSAN vocabulary as PA_fr_lib above. Changed statements: pconsts_transport takes one disjointness premise per DU PCONSTS piece (band C @P_BANDC_OFF 16 B, band A @P_BAND_OFF 48 B, band B @P_BANDB_OFF 112 B, in PCONSTS order); warm / wpres / warm_disjoint* / warm_outside* / presP_arm through the AddrU stdout FILE / buffer names. Proof-only change (    size gate):                    's A4 transport computes the 4096-byte cell's size once by conversion (was cbn, 9 s). Same module base name and lemma names (   ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_minv () := KReplay.lz_vm "##R{I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C!sw[6Malloc8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj!uR^!vK'5VmRep9aef_cellsC:!swZ4D17b2DU5DUImg5pseg!ssk:PAEF_BLOCK!sxj8!sx$EXTI47Corelib4Init5Logic3and!vy^3Lib4Step8rw!vs%K!t419Datatypes4list02I!t9_5Cells4cell00K!spk4C45stdpp9bitvector;definitions7Z_to_bv!uP,7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z!si/!v~81C56Stdlib6ZArith6BinInt1Z3add!vQl2C!#4hi9d_sched3!sxoalloc_n!udl1!tj\4!tg$Prelim7zlength!~6\6Common3Dsl8DslBytes4byte!sxk!v^%!wV$_ext!wXk5d_cfg!#4,72ex00I!{9A0I!}U@2bv!si4!t''q!t'>3nat00C!sE;6!ws&!sF13Nat3subK!s|@2!sEA1!zWl5!u5<3app!sC,5Lists7ListDef3mapI!#3k>0K!vm73and01!#4qF1!#9F_5FrameB!#9G&_transportC>!#;Wa3Tr22Sp7PA_minv5AMinv:T!t-'sAwarm_disjoint_img!#6L;6of_natC!x8e:!u\%sizeC4!t<&9micromega;ZifyClasses7rew_iff!#81<max!#94?!#8l=sub!tMB5mkrelC!y177iff_sym!t,34Znat5Nat2Z7inj_iffK!}`;1!tMB6mkapp2!t1+5!t0$8PeanoNa!}P+!tQ>;inj_sub_max!sM>9is_nonne!xl=2le!sB<8max_spec!#4B8or00!s~>tI!u|5:ZM!v/,!sW$!z$$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#81<uni!t\?4ki!#3|$!tXK!sQ77EnvRing5PExpr!stF3Op2!#Bg-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#7@3!sF31!t@A=!t@0C!y7<4find!vgE3!y[F6!~O:x01!#3Q78eq_ind_r".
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
(** pieces of the stack/V window, the stdout FILE (AddrU.d___stdout_FILE, 232) and its buffer (AddrU.d_stdout__buf + 8, 1024), scratch payload intervals [S] *)
Definition warm (W : list (Z * Z)) (lo hi : Z) (S : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = AddrU.d___stdout_FILE /\ snd iv = AddrU.d___stdout_FILE + 232)
                          \/ (fst iv = (addr! (AddrU.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.

(** the scratch intervals lie in the payloads of the arena's three scratch blocks (the tail of [LA] past [lib_arena]) *)
Definition scr_tail (LA : list block) : list block := skipn (length LA - 3) LA.
Definition scr_ivs (LA : list block) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= blk_addr b + blk_size b.

Lemma lib_arena_scr_tail : forall LA, LA = lib_arena LA ++ scr_tail LA.
Proof. intros LA. unfold lib_arena, scr_tail. symmetry. apply firstn_skipn. Qed.
Lemma In_scr_tail : forall b LA, In b (scr_tail LA) -> In b LA.
Proof. intros b LA H. rewrite (lib_arena_scr_tail LA). apply in_or_app. right. exact H. Qed.

Lemma warm_disjoint : forall W lo hi S A n,
  warm W lo hi S -> (A + n <= lo \/ hi <= A) -> (A + n <= AddrU.d___stdout_FILE \/ AddrU.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrU.d_stdout__buf + 0x8)) \/ (addr! (AddrU.d_stdout__buf + 0x8)) + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi S A n WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. destruct (H4 _ F1); cbn in *; Lia.lia.
Qed.

Lemma warm_outside : forall W lo hi S x,
  warm W lo hi S -> (x < lo \/ hi <= x) -> ~ (AddrU.d___stdout_FILE <= x < AddrU.d___stdout_FILE + 232) -> ~ ((addr! (AddrU.d_stdout__buf + 0x8)) <= x < (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros W lo hi S x WA H1 H2 H3 H4. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|F1]]]; try Lia.lia. pose proof (H4 _ F1); cbn in *; Lia.lia.
Qed.

Lemma warm_nil : forall lo hi S, warm [] lo hi S.  Proof. intros. constructor. Qed.
Lemma warm_cons_stk : forall l h W lo hi S, lo <= l -> h <= hi -> warm W lo hi S -> warm ((l, h) :: W) lo hi S.
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_file : forall W lo hi S, warm W lo hi S -> warm ((AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232) :: W) lo hi S.
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_buf : forall W lo hi S, warm W lo hi S -> warm (((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) :: W) lo hi S.
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma warm_cons_scr : forall iv W lo hi S, In iv S -> warm W lo hi S -> warm (iv :: W) lo hi S.
Proof. intros. constructor; [right; right; right; assumption| assumption]. Qed.

(** the window shape [presP_arm] asks of a footprint: below SPF from lo, inside V, FILE, BUF, or a scratch interval *)
Definition wpres (splo sp : Z) (S : list (Z * Z)) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (splo <= fst iv /\ snd iv <= sp) \/ (sp + P_V_OFF <= fst iv /\ snd iv <= sp + P_V_OFF + 648)
                          \/ (fst iv = AddrU.d___stdout_FILE /\ snd iv = AddrU.d___stdout_FILE + 232) \/ (fst iv = (addr! (AddrU.d_stdout__buf + 0x8)) /\ snd iv = (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) \/ In iv S) W.
Lemma wpres_nil : forall splo sp S, wpres splo sp S [].  Proof. intros. constructor. Qed.
Lemma wpres_cons_stk : forall l h splo sp S W, splo <= l -> h <= sp -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_V : forall l h splo sp S W, sp + P_V_OFF <= l -> h <= sp + P_V_OFF + 648 -> wpres splo sp S W -> wpres splo sp S ((l, h) :: W).
Proof. intros. constructor; [right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_file : forall splo sp S W, wpres splo sp S W -> wpres splo sp S ((AddrU.d___stdout_FILE, AddrU.d___stdout_FILE + 232) :: W).
Proof. intros. constructor; [right; right; left; cbn; Lia.lia| assumption]. Qed.
Lemma wpres_cons_buf : forall splo sp S W, wpres splo sp S W -> wpres splo sp S (((addr! (AddrU.d_stdout__buf + 0x8)), (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) :: W).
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
(*           (DU): the r2 UBSan PCONSTS has three pieces, band C [SPF+48, +64), band A [SPF+96, +144) (any_failed @104),
   band B [SPF+152, +264) (rep @240): one disjointness premise per piece, in PCONSTS order (r2 plain: band A 184 B, prime 8 B). *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PCC & PCA & PCB) MU WM DJC DJA DJB. exists af, rp. unfold PCONSTS in *. split; [| split].
  - eapply rw_cells_transport; [exact PCC| exact MU| exact WM| exact DJC].
  - eapply rw_cells_transport; [exact PCA| exact MU| exact WM| exact DJA].
  - eapply rw_cells_transport; [exact PCB| exact MU| exact WM| rewrite const_cellsB_size; exact DJB].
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
    sf_img : forall iv, In iv S -> (AddrU.img_hi <= fst iv \/ snd iv <= AddrU.img_lo) /\ snd iv <= ATOP /\ fst iv <= snd iv /\ 0 < fst iv;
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

    (** a cell range in the image [AddrU.img_lo, AddrU.img_hi) clear of FILE/BUF: untouched *)
    Lemma warm_disjoint_img : forall A n, AddrU.img_lo <= A -> A + n <= AddrU.img_hi -> 0 <= n ->
      (A + n <= AddrU.d___stdout_FILE \/ AddrU.d___stdout_FILE + 232 <= A) -> (A + n <= (addr! (AddrU.d_stdout__buf + 0x8)) \/ (addr! (AddrU.d_stdout__buf + 0x8)) + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. eapply warm_disjoint; [exact WA| Lia.lia| exact H4| exact H5|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.
    Lemma warm_outside_img : forall x, AddrU.img_lo <= x < AddrU.img_hi -> ~ (AddrU.d___stdout_FILE <= x < AddrU.d___stdout_FILE + 232) -> ~ ((addr! (AddrU.d_stdout__buf + 0x8)) <= x < (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) -> outside W x.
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

    Lemma aef_cells_frame_arm : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      ltac2:(KReplay.run1z (kr_t_PA_minv ()) [] "#''yp%1p%2p%3p'2g0000g001AS10g002OS11g003US12O3g004]S13Q11Q12g005nS14g007;S15g008MS16p,1mf0O7g009]S17g00:8S18Q14p,1mQ!sP$;CS19g00;cS1:g00<mg00>7S1;g00>]S1<g00?;S1=Q!s%$g00?`S1>O1O1S1?O1S1@O1S1Ag00@ES1BQ!sB$2O1g00@cS1CQ1:O1O3S1DO4S1EQ17Q!tR+g00ACS1FQ15Q1BQ!sv%GO2S1HQ19Q!t`$A`S1IQ1;Q1<Q!tT'Q!tC%J!tT%KO1S1Lg00BjS1MQ10!v6%f1O4O2O1!sp%Q!sk&Lg00D<S1N!sN6!tz'O3O4!tv0Q!tq,JO1S1OO2S1P!tq+ENS1Q!t++FXS1Rg00GeS1Sg00I7S1Tg00JNS1U!tD11O2!tH24g00K\S1Vg00L6S1Wg00LVQ1AO1S1XO1S1YQ1YQ!x<$M9S1Zg00MSS1[g00N2S1\Q1Xf0O2S1]g00NRS1^g00NiS1_Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00OHO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1`Q1\Q1SQ1TQ!%aB-2O4O1S1aO2O2O3!%bV-6!%bC'OgS1bQ1`g00Q1S1cQ1Xg00QNS1dg00QjS1eQ1XQ1;!%ac%fQ1aO4f0O3O2!%b?-O2i204restpB0120!tB$2Q!%gt&Q14Q15Q16p,2m'f2O7f0Q!%f51Q!%eu&!%e''Q!%eN-4!%eN7Q!%eI-4!%eIE!%e6%Q!%e1&Q1R!vY64!%du8Q1VQ!%dY&Q1ZQ1[Q1]Q1^Q!wI;5!wI%g!wI<Q!wD$Q!w?$Q1dQ!w5&fQ1g!w,9!v}1!v]M5!v]E5!v]^g!vKf6!vK%h!vKVh!vKC!zH;6!zH%!vcJ7!vcE7!zBl8!zBj9!vu%i!vuVi!vuE!uOHi!u=f:!u=%j!u=Vj!u=A!y2;:!y23!w~I;!w~j=!ug%k!ugVk!ugC!tYR>!tY%l!tYVl!tY?!w@;>!w@%!tnL@!tn%m!tnVm!tn9!tH-\Q1Xf1O2!tO?A!tO%n!tOVnO4f1!tO3!v7;B!v7%!tg-3!tgAC!zK+!tdQ!sl1D!sl$4f4!tv3g00RHS1o!t&'2m'Q1B!%|@,!s%6g00RcS1pQ1p!s7$p!s%'?!#@\$q!#@}BrQ1D!#6R/!tD$FQ1rQ!%}}$s!#7j>E!#7jDE!#7j4S1tO4S1u!tD9OO2S1v!~|HE!y@%w!#3#2S1xO4S1y!}RTF!sw%zO2S1{O2S1|!xY,!wUG!wG-=Q!wCE}!yPCzO4S1~!~R=S20O2S21O2S22O2g00SHS23!zY%Wp,1m!u-&rQ1DfAp,2MUp,2WMg00T^S24Q1rg00VQS25g00W1S26Q1D!tl$27g00X?S28!|205O2S29!vc1wO2S2:O2S2;O3S2<!sW$eQ25Q29O1S2=g00XfS2>g00YCS2?g00YaS2@!vo:K!vA+2A!s,%BO1S2C!sx$:O1S2D!}=%S2Eg00Z>S2F!tp$e!ty%O1Q25!tS%O1!s?$[g00Zc!tf+f1!sI$f0O1O3!sZ%f1f0O3g00[@!s1$2O3i211y!w/$1i221x!s1$2S2GQ29Q!uK$[cS2H!sy$=O2Q2;!tP$eQ2>Q2?Q2!so'2i231m!sd$3i241n!s1$4S2IQ2CQ2D!x#$\=S2J!tz%!uA'eQ1eg00\cS2K!uq$!s%%Ig00]CS2LQ1`!sg$!tP%CO2S2MQ2:Q2D!s:'DO2OBO<f1O4S2NQ!vL$]jS2OQ1{O1S2Pg00^OS2Q!t~$5!s<&RO2S2SQ2O!xa&7O2S2TO1S2UQ!sQ+2TO!z5$Vg00^kS2W!ui%!t_$5!|l9H!#6>$S2XO1S2YO2S2ZO2S2[g00_MS2\!&/[$_gS2]!st$ZO2!wy'>!s7'S2^Q2Z!{w%7!t]$ZQ2?!sO,^Q2?O3O2O2S2_!wP+!te?I!#7}%1!s[%`!w?$Cg00`CS2aO1Q1WQ2aO1g00`oS2b!yl$g00aMS2c!s3+kS2dg00bOS2e!s;'c:S2fg00cYS2gQ2gg00d9S2hg00dYS2i!xN%eDS2j!tC$!{s12B!#32,2kO2S2lg00egS2mQ!sX&rO2S2nO4g00fNS2oO7g00fnQ!tR&Q2hO2S2pg00gPf0f2Q2Hg00hBS2qg00hbS2r!vY%!s6$iBf0f2O2Q2rO3dg00in!vr$?f1O3O4S2si254__ffpB2125i268__varmap!s8$6i275__wit!s5$!wf%k!tu&tf0i287__arith!sG$8i292z1!s2$9i2:2H!s2%:i2;5cstr0!s5$;i2<4cstr!s4$<i2=3LR!sA%=Q2teQ!{B$Q2PQ2SQ2UQ2VQ2[Q2_Q!x;'Q!x6/Q!x1&Q!x+&Q2d!vN,fQ!wp$Q2hQ!wf'jMS2u!u~$nQ!wo,>!{1%vO3S2wQ!wX,!#8pC!s%5!#9#$>!xX'xO1!s$AS2yO2S2zO4Q2oO7Q2pQ2s!wX%!wL%!wC,!#<B%!t~,{Q2yO2f!v[%8!w?%!w9%!w0%!w$%!vy'!sg'2!~a$|!sb$!w4~e!vc&2?O2S2}!vt$v!u\F2?!uY,!uQM2?!uN$!uFbg00k0S2~!uK9!ub@!yMA!#?,'=!#Cc0!s5/!yJ'30!yHB31O2S32!vj+!tf@!{S$32!ti7pQ!z]/S33O2O3S34!u@$n!t,&!ws?\!w@${Q31O2!yv&31Q33O2S35!#3/$36!x4M!su%|!su%36!z\f!x7rp!x=7!#DV,!x$CO1S37O2S38!x&O8!t\,2AO1S39!wn%:!wnU7!wn,7Q39O2S3;!wn&<!wnV7O2Q3<O2eO7O:Q1oQ1uQ22Q!#F26sQ1tf=!#F2+Q24Q1sQ25Q26Q1t!v:%=!#4<~2l!vN$!#8K1G!vj%>!#4GFkQ1sO2S3?!vGJ3?!#6]~!y5'>!zk-@O1S3@O2S3AO3S3B!uh$!#9QJsQ!sa%C!#9LUsQ3=O2S3D!#9L~!#9L%}Q2mQ3A!#9AH3@!uAKS3E!sZ'=!#4%~!#4%<!wv%!#8#I!#7M$!zw+!~]D3C!#7M'35!{/&F!~RR3D!#7B%F!v?~!v?E!#6<H!#5v$!v?Q!#5v%3;!v?&G!v?V7O2Q3G!#5k-yQ21!#5k7vQ1xf9!#5k1v!#5k&x!#5k$H!#5k~!#5k8O!#5k$I!#5kIvO2S3J!#5kJJ!#5k~!#5k&IQ!#5X$K!#5XOv!#5X%L!#5XUvQ3HO2S3M!#5X%!#3T+H!|;~!|;?K!#3TTI!|;LL!#3T/!xp$N!|;SM!#3T%N!v?~!v?E!#3TO!v?P!#3T,!v?$O!v?V7O2Q3O!#3T%g00kTQ1YQ20f5Q1oQ2<!#cW/!#baCwO4f5!#b^0S3PO4f1Q2M!#`w,6Q3PO1O1Q2CO3!#4i7!t98~f6!t'3Qf1!#561}!t0'Q!#56$RQ!#bs16O2S3SQ!#f,$!ta'3SO1S3T!#[J0R!#ao%3UQ!#aj>2GQ3SQ3T!#_/%3TO2Q1|Q!#`@%RO2Q!#`;6Q!#`60Q!#`1+MQ1{Q2R!#_~&R!#_~%2O4S3VQ3UQ2OQ2!#m_QG!#m_%7!#gD11S3WO1S3XQ!#`;'3WO1O2S3Y!t6$XO1S3Z!sD'YO2S3[!#`|+9O2S3\O1S3]!sg-\!sg%^Q!#`wFJ!#_8+S3_O2S3`Q2\Q17Q!#`g$3_!#`g1!sK%aQ3_!#`g,3_!#`g-3a!#`g+3b!#`gGK!#`g/3cQ!#;Ai!#;8$}O2S3d!#;6I}!}~,i2>2z!sK%>i2?2H!s2%?i2@5cstr!#^@$@!~A5g00knS3!z#%C!s+$!#9>$}f0O2S3fQ2yO2i2A1zpB012AQ!yq%3XQ3YQ3ZQ3[Q3]Q3^Q3`Q3bQ!v/g!#<%$d!#ZV&CO2S3gO3S3h!#<4O}!sa&i!#<44>!v<%!v3;Q3Rf0O6Q!v522?f0!#p3%!u}~!u}+!#J~$g!#J~H2C!uYf!#8<$f!#<A/!zP$j!umq!#;kVh!#?+Td!#;kKi!#>@%j!vco!#<e,!vc$k!vc~!vcP!#?PO!vcP7O2Q3k!vcXO7O:i2B3SZ4!s>$BO4!s$'!$&J:EO7ei2C2A4!vv$Ci2D2LR!s2$D!#u|$n21110!s#$12!s/&i2E1H!sK$E!#{6$!sQ'0!sQ-122000!sL%i2F2A3!s2$F!sR7!s/%!sR'G2A!xU%G!tQ=!sR'H2A1!s2$H!s~EI1d!s1$Io").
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
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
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
    intros F d d' st st' m m' W S c c' LA LBL errv V REL WF CH HP LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK BAND' MU WM WA SI MI' ST' SO' HEQ SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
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
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply (aef_cells_frame_arm W (ac_lo F) (ac_sp F + P_LOCALS_OFF) S st (ac_lb F) LA LBL m m'); side WA HP SI CE MU WM. exact AEF. }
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by Lia.lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + P_V_OFF <= x < ac_sp F + P_V_OFF + 648))) ->
                  ~ (AddrU.d___stdout_FILE <= x < AddrU.d___stdout_FILE + 232) -> ~ ((addr! (AddrU.d_stdout__buf + 0x8)) <= x < (addr! (AddrU.d_stdout__buf + 0x8)) + 1024) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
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
