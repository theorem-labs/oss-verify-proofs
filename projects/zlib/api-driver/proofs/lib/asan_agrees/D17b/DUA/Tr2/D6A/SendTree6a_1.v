(*             (            ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as r2 BtFrameFk6a / DeflKitF6a dkf_open) *)
(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 d96a7f3075764b63849d8a6bc9c929c4 *)
(* unit-d            (ASan trees.c,          ): send_tree on the dsl ASan image in the footprint form, part 1: the
   premise bundle (send_tree_run6aF's premises), the walk's invariants and register sets at its join points, and the
   shadow facts every site reads. D6U/SendTree6u's walk re-cut to the ASan code (f_send_tree =        ):
     +0xfc  loop head (HREGSA)        +0xf0  latch (JREGSA)         +0x130 emit (DREGSA)
     +0x154 repeat loop (RREGSA)      +0x25c repeat branch          +0x2ec emit cases (E2REGSA)
     +0x600 REP_3_6 (R6REGSA)         +0x708 its 2 bits (R6BREGSA)  +0x3f8 REPZ (ZREGSA)
     +0x7f4 REPZ_3_10's 3 bits        +0x8c4 REPZ_11_138's 7 bits (Z3REGSA)
     +0x9d0 the next counts (GREGSA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApiF6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* send_tree_run6aF's premises, one record (U's STH, with the ASan facts and the footprint) *)
Record STHa (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (t : tree_id) (mc : Z) (RNG : footprint) : Prop := {
  sta_ret : ret_ok ra;
  sta_L : BRH F S p PBL;
  sta_fr : call_frame F mem S (p_pending_buf p) PBL sp ST_FRAME6a;
  sta_br : BR6a F mem0 S p PBL mem ds;
  sta_t : t = TL \/ t = TD;
  sta_mc : 0 <= mc /\ mc + 1 < tsize t;
  sta_len : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15;
  sta_dl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536;
  sta_bc : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15;
  sta_bl : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16;
  sta_binv : BINV PBL ds;
  sta_pbl : 0 < PBL;
  sta_ub : UBT S p;
  sta_safe : RefSendTree4.send_tree_safe PBL ds t mc;
  sta_SB : shbase_ok s6a_segs mem;
  sta_SS : shz0 s6a_segs mem S dsl_SIZE;
  sta_SP : shz0 s6a_segs mem (p_pending_buf p) PBL;
  sta_AS : amem_rng S dsl_SIZE;
  sta_AP : amem_rng (p_pending_buf p) PBL;
  sta_SPH : HIGHMEM_LO + ST_FRAME6a <= sp;
  sta_SP47 : sp <= 2 ^ 47;
  sta_RI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
  sta_RF : rng RNG (sp - ST_FRAME6a) ST_FRAME6a;
  sta_RS : rng RNG S dsl_SIZE;
  sta_RSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE));
  sta_RP : rng RNG (p_pending_buf p) PBL;
  sta_RPs : rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) }.

Lemma amem_bnd : forall a n, amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof. intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 160).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STHa F mem0 mem S p PBL ds ra sp t mc RNG.

Let HLb : BRH F S p PBL := sta_L _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp ST_FRAME6a := sta_fr _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSS : shz0 s6a_segs mem S dsl_SIZE := sta_SS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP : shz0 s6a_segs mem PB PBL := sta_SP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := sta_AS _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := sta_AP _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + ST_FRAME6a <= sp := sta_SPH _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := sta_SP47 _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sta_t _ _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma Htt2 : toff t + 4 * tsize t <= 2748 /\ tsize t <= 573 /\ toff t mod 2 = 0 /\ 212 <= toff t.
Proof. destruct Ht as [-> | ->]; cbn [toff tsize]; (split; [lia | split; [lia | split; [reflexivity | lia]]]). Qed.

(* ---- the walk's invariants ---- *)
(* U's PURE: the trees, the pending buffer's length and the tree lengths do not move *)
Definition PURE (s : deflate_state) : Prop :=
  BINV PBL s
  /\ (forall t', tree_fc s t' = tree_fc ds t') /\ (forall t', tree_dl s t' = tree_dl ds t')
  /\ arr_len (ds_pending_buf s) = PBL /\ tree_lens s.
(* what the loop writes: the state and the pending buffer; the prologue also writes its frame *)
Definition GI : franges := [(S, 5968); (PB, PBL)].
Definition GIF : franges := [(S, 5968); (PB, PBL); (SP, 160)].
Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ PURE s /\ agree_out GI m0 m.

(* the prologue's frame: the thirteen saves (ra, s0 - s11) and the six spills the emit paths reload *)
Definition FRMS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + 152) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + 144) 8 (bv_unsigned (getr regs0 8)) /\ cell s6a_segs m (SP + 136) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + 128) 8 (bv_unsigned (getr regs0 18)) /\ cell s6a_segs m (SP + 120) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + 112) 8 (bv_unsigned (getr regs0 20)) /\ cell s6a_segs m (SP + 104) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + 96) 8 (bv_unsigned (getr regs0 22)) /\ cell s6a_segs m (SP + 88) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + 80) 8 (bv_unsigned (getr regs0 24)) /\ cell s6a_segs m (SP + 72) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6a_segs m (SP + 64) 8 (bv_unsigned (getr regs0 26)) /\ cell s6a_segs m (SP + 56) 8 (bv_unsigned (getr regs0 27))
  /\ cell s6a_segs m (SP + 48) 8 65535 /\ cell s6a_segs m (SP + 40) 8 (S + 2748)
  /\ cell s6a_segs m (SP + 32) 8 (S + 2814) /\ cell s6a_segs m (SP + 24) 8 (S + 2820)
  /\ cell s6a_segs m (SP + 16) 8 (S + 2822) /\ cell s6a_segs m (SP + 8) 8 (S + 2816).

(* the registers that hold through the loop: bi_buf's, the bl_tree's REP_3_6 and REPZ_3_10 entries', pending_buf's,
   pending's and bi_valid's addresses, the tree, mc + 1, 16, the shadow base, sp *)
Definition KREGSA (R : bvmap 5 word) : Prop :=
  getr R 10 = zw (S + 5936) /\ getr R 11 = zw T /\ getr R 13 = zw (S + 2812) /\ getr R 14 = zw (S + 16)
  /\ getr R 15 = zw (S + 40) /\ getr R 30 = zw (S + 5940) /\ getr R 18 = zw (S + 2818) /\ getr R 20 = zw (mc + 1)
  /\ getr R 21 = zw 16 /\ getr R 23 = zw 2147450880 /\ getr R 2 = zw SP.
(* pins: S = EVar 32, T = EVar 36, mc = EVar 37, SP = EVar 45 *)
Definition KP : list (Z * expr) :=
  [(10, EAdd (EVar 32) (ELit 5936)); (11, EVar 36); (13, EAdd (EVar 32) (ELit 2812)); (14, EAdd (EVar 32) (ELit 16));
   (15, EAdd (EVar 32) (ELit 40)); (30, EAdd (EVar 32) (ELit 5940)); (18, EAdd (EVar 32) (ELit 2818));
   (20, EAdd (EVar 37) (ELit 1)); (21, ELit 16); (23, ELit 2147450880); (2, EVar 45)].
(* the shadow offsets the emit computes once (srl by 3, not yet based) *)
Definition SHRA (R : bvmap 5 word) : Prop :=
  getr R 1 = zw ((S + 5940) / 2 ^ 3) /\ getr R 7 = zw ((S + 5936) / 2 ^ 3)
  /\ getr R 25 = zw ((S + 16) / 2 ^ 3) /\ getr R 24 = zw ((S + 40) / 2 ^ 3).
Definition SHP : list (Z * expr) :=
  [(1, EShr (EAdd (EVar 32) (ELit 5940)) 3); (7, EShr (EAdd (EVar 32) (ELit 5936)) 3);
   (25, EShr (EAdd (EVar 32) (ELit 16)) 3); (24, EShr (EAdd (EVar 32) (ELit 40)) 3)].

(* +0xfc, the loop head: n done, c = L n the current length, k its count, pl the previous length, (mx, mn) *)
Definition HREGSA (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  KREGSA R /\ getr R 9 = zw n /\ getr R 8 = zw c /\ getr R 26 = zw k /\ getr R 6 = zw pl
  /\ getr R 17 = zw mx /\ getr R 5 = zw mn.
(* +0x130, an emit: s11 = c, s1 = n + 1, s0 = nl, t4 = k + 1 *)
Definition DREGSA (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  KREGSA R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw (k + 1)
  /\ getr R 26 = zw k /\ getr R 6 = zw pl /\ getr R 17 = zw mx /\ getr R 5 = zw mn.
(* +0x2ec, the emit's cases (count >= mn) *)
Definition E2REGSA (R : bvmap 5 word) (n pl c nl k : Z) : Prop :=
  KREGSA R /\ SHRA R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw (k + 1)
  /\ getr R 26 = zw k /\ getr R 6 = zw pl.
(* +0x154, the repeat loop: j sends of c left; t3 = &bl_tree[c].fc, s10 = &bl_tree[c].dl *)
Definition RREGSA (R : bvmap 5 word) (n c nl j : Z) : Prop :=
  KREGSA R /\ SHRA R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw j
  /\ getr R 28 = zw (S + 2748 + 4 * c) /\ getr R 26 = zw (S + 2748 + 4 * c + 2).
(* +0x600, REP_3_6 with cnt the count its two bits send *)
Definition R6REGSA (R : bvmap 5 word) (n c nl cnt : Z) : Prop :=
  KREGSA R /\ SHRA R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw cnt.
(* the three shadow offsets that outlive a code's send (its send reuses t2) *)
Definition SHRB (R : bvmap 5 word) : Prop :=
  getr R 1 = zw ((S + 5940) / 2 ^ 3) /\ getr R 25 = zw ((S + 16) / 2 ^ 3) /\ getr R 24 = zw ((S + 40) / 2 ^ 3).
Definition SHPB : list (Z * expr) :=
  [(1, EShr (EAdd (EVar 32) (ELit 5940)) 3); (25, EShr (EAdd (EVar 32) (ELit 16)) 3);
   (24, EShr (EAdd (EVar 32) (ELit 40)) 3)].
(* +0x708, after REP_3_6's code: bi_valid in a2, and the shadow bytes of bi_buf (a7) and bi_valid (t3) based *)
Definition R6BREGSA (R : bvmap 5 word) (n c nl cnt bv : Z) : Prop :=
  KREGSA R /\ SHRB R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw cnt
  /\ getr R 12 = zw bv
  /\ getr R 17 = zw ((S + 5936) / 2 ^ 3 + 2147450880) /\ getr R 28 = zw ((S + 5940) / 2 ^ 3 + 2147450880).
(* +0x3f8, a run of zeros: count k + 1 *)
Definition ZREGSA (R : bvmap 5 word) (n nl k : Z) : Prop :=
  KREGSA R /\ SHRA R /\ getr R 27 = zw 0 /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 26 = zw k.
(* +0x7f4 / +0x8c4, after REPZ_3_10's / REPZ_11_138's code *)
Definition Z3REGSA (R : bvmap 5 word) (n nl k bv : Z) : Prop :=
  KREGSA R /\ SHRB R /\ getr R 27 = zw 0 /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 26 = zw k
  /\ getr R 12 = zw bv
  /\ getr R 17 = zw ((S + 5936) / 2 ^ 3 + 2147450880) /\ getr R 28 = zw ((S + 5940) / 2 ^ 3 + 2147450880).
(* +0x9d0, after an emit *)
Definition GREGSA (R : bvmap 5 word) (n c nl : Z) : Prop :=
  KREGSA R /\ getr R 27 = zw c /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl.
(* +0xf0, the latch: s11 = the next pl, t4 = the next count, (a7, t0) the next (mx, mn) *)
Definition JREGSA (R : bvmap 5 word) (n pl' nl k' mx' mn' : Z) : Prop :=
  KREGSA R /\ getr R 27 = zw pl' /\ getr R 9 = zw (n + 1) /\ getr R 8 = zw nl /\ getr R 29 = zw k'
  /\ getr R 17 = zw mx' /\ getr R 5 = zw mn'.

(* the registers a site may change: all but zero, sp, gp and tp *)
Definition CLOBI : list reg :=
  [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* the table functions: the tree's lengths, the bl_tree's codes and lengths (U's stF) *)
Definition stF (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb (tree_dl ds t) x | 1%nat => pb (ds_bl_tree_fc ds) x | _ => pb (ds_bl_tree_dl ds) x end.

(* the shadow bytes every site reads, in any memory that agrees with the entry one outside GIF *)
Definition SHM (m : word -> option byte) : Prop := shz0 s6a_segs m S 5968 /\ shz0 s6a_segs m PB PBL.

Lemma disj_GIF : forall P len, amem_rng P len -> 0 < len -> disj_franges GIF (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len HP Hl x Hx Hin. unfold GIF in Hin. cbn [in_franges] in Hin.
  assert (HF : amem_rng SP 160)
    by (pose proof HSPH; pose proof HSP47; unfold ST_FRAME6a in *; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold dsl_SIZE in HAS'.
  destruct Hin as [Hin | [Hin | [Hin | []]]].
  - apply (shadow_rng_apart S 5968 P len HAS' HP Hl x Hx). cbn [in_franges]. left. exact Hin.
  - apply (shadow_rng_apart PB PBL P len HAP' HP Hl x Hx). cbn [in_franges]. left. exact Hin.
  - apply (shadow_rng_apart SP 160 P len HF HP Hl x Hx). cbn [in_franges]. left. exact Hin.
Qed.

Lemma SHM_of : forall m, agree_out GIF mem m -> SHM m.
Proof.
  intros m Hag. pose proof HAS as HAS'. unfold dsl_SIZE in HAS'.
  pose proof (proj1 HLb) as HS'. unfold dsl_SIZE in HS'.
  split.
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HAS' | lia] | exact HSS].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HAP | exact (sta_pbl _ _ _ _ _ _ _ _ _ _ _ _ HH)] | exact HSP].
Qed.

Lemma agree_GIF_GI : forall m0 m, agree_out GIF mem m0 -> agree_out GI m0 m -> agree_out GIF mem m.
Proof.
  intros m0 m H1 H2 x Hx. rewrite (H2 x), (H1 x); [reflexivity | exact Hx |].
  intros Hin. apply Hx. unfold GI, GIF in *. cbn [in_franges] in *. tauto.
Qed.

Lemma FRMS_keep : forall m1 m2 regs0, agree_out GI m1 m2 -> FRMS m1 regs0 -> FRMS m2 regs0.
Proof.
  intros m1 m2 regs0 Hag HF. pose proof HCF as (Hk & _ & _ & HdS & HdP). unfold ST_FRAME6a in *. unfold dsl_SIZE in HdS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  assert (D : forall a, SP <= a -> a + 8 <= sp -> disj_franges GI a (Z.of_nat 8)).
  { intros a H1 H2. unfold GI. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_cons; [cbn; lia|].
    apply disj_franges_nil. }
  destruct HF as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19).
  unfold FRMS. repeat split;
    (eapply (cell_agree_out s6a_segs GI m1 m2 _ 8 _ Hag); [apply D; lia | lia | cbn; lia | eassumption]).
Qed.

(* U's PURE lemmas *)
Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof.
  intros s v l (P1 & P2 & P3 & P4 & P5) Hl Hr. unfold PURE.
  split; [apply send_bits_BINV; assumption|].
  split; [intros t'; rewrite sb_tree_fc; apply P2|]. split; [intros t'; rewrite sb_tree_dl; apply P3|].
  split; [rewrite sb_pbl; exact P4 | apply sb_lens; exact P5].
Qed.

Lemma PURE_Len : forall s i, PURE s -> Len s t i = L i.
Proof. intros s i (_ & _ & P3 & _). unfold Len. rewrite P3. reflexivity. Qed.
Lemma PURE_blc : forall s c, PURE s -> blc s c = (BC c, BL c).
Proof. intros s c (_ & P2 & P3 & _). unfold blc, Code, Len. rewrite P2, P3. reflexivity. Qed.

End Walk.
End FXG.
