(* reloc14 e9691eb35154a2ec9d221f44ffd0e11f *)
(* unit-d            (ASan trees.c,           /       ): compress_block on the dsl ASan image in the footprint form,
   part 1: the premise bundle (compress_block_run6aF's premises), the walk's invariants, the shadow facts every site
   reads, and the prologue. D6U/CompressBlk6u's walk re-run through E1/SymEx2F's symexF, with a shadow check before
   every load and store of the state, the pending buffer, the trees and the static tables. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TreesRod6a TreesRodA6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import BuildTreeLib.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* compress_block_run6aF's premises, one record (U's CBHu, with the ASan facts and the footprint) *)
Record CBHa (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint) : Prop := {
  cba_ret : ret_ok ra;
  cba_L : BRH F S p PBL;
  cba_fr : call_frame F mem S (p_pending_buf p) PBL sp CB_FRAME6a;
  cba_br : BR6a F mem0 S p PBL mem ds;
  cba_rod : trees_rod_clearA mem;
  cba_ok : compress_block_ok PBL ds lfc ldl dfc ddl;
  cba_T : forall m s', BR6a F mem0 S p PBL m s' ->
    (forall t, tree_fc s' t = tree_fc ds t) -> (forall t, tree_dl s' t = tree_dl ds t) -> trees_rod_clearA m ->
    cells s6a_segs m LT 4 2 286 (arr_get lfc) /\ cells s6a_segs m (LT + 2) 4 2 286 (arr_get ldl)
    /\ cells s6a_segs m DT 4 2 30 (arr_get dfc) /\ cells s6a_segs m (DT + 2) 4 2 30 (arr_get ddl);
  cba_LT : 0 <= LT /\ LT + 1144 <= 2 ^ 63;
  cba_DT : 0 <= DT /\ DT + 120 <= 2 ^ 63;
  cba_sn : 0 <= ds_sym_next ds /\ ds_sym_next ds + 3 < 2 ^ 31;
  cba_LB : 0 <= ds_lit_bufsize ds < 2 ^ 32;
  cba_PBL : 0 < PBL;
  cba_al : S mod 8 = 0;
  cba_pb0 : 0 < p_pending_buf p;
  cba_lt0 : 0 < LT /\ LT mod 2 = 0;
  cba_dt0 : 0 < DT /\ DT mod 2 = 0;
  cba_lfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15;
  cba_dfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15;
  cba_SB : shbase_ok s6a_segs mem;
  cba_SS : shz0 s6a_segs mem S dsl_SIZE;
  cba_SP : shz0 s6a_segs mem (p_pending_buf p) PBL;
  cba_AS : amem_rng S dsl_SIZE;
  cba_AP : amem_rng (p_pending_buf p) PBL;
  cba_TAB : trees_tab_shz mem;
  cba_SLT : shz0 s6a_segs mem LT 1144;
  cba_SDT : shz0 s6a_segs mem DT 120;
  cba_ALT : amem_rng LT 1144;
  cba_ADT : amem_rng DT 120;
  cba_SPH : HIGHMEM_LO + CB_FRAME6a <= sp;
  cba_SP47 : sp <= 2 ^ 47;
  cba_RI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
  cba_RF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a;
  cba_RS : rng RNG S dsl_SIZE;
  cba_RSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE));
  cba_RP : rng RNG (p_pending_buf p) PBL;
  cba_RPs : rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL));
  cba_RTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO);
  cba_RLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144));
  cba_RDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120));
  cba_RLT : rng RNG LT 1144;
  cba_RDT : rng RNG DT 120 }.

(* an application range's bounds without amem_rng's disjunction (lia splits every disjunction in the context) *)
Lemma amem_bnd : forall a n, amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof. intros a n H. unfold amem_rng, SHB, HIGHMEM_LO in H. lia. Qed.

(* the first 112 bytes of a 116-byte table: whole granules, so clear shadow *)
Lemma shz_pre112 : forall m P, (P = AddrA.d_extra_lbits \/ P = AddrA.d_base_length) ->
  shz s6a_segs m P 116 -> shz0 s6a_segs m P 112.
Proof.
  intros m P HP (r & _ & H0 & H1 & H).
  assert (E1 : nshz P 116 = 15%nat) by (destruct HP as [-> | ->]; vm_compute; reflexivity).
  assert (E2 : nshz P 112 = 14%nat) by (destruct HP as [-> | ->]; vm_compute; reflexivity).
  unfold shz_bytes in H1, H. rewrite E1 in H1, H. cbn [Nat.pred] in H1, H.
  rewrite length_app, repeat_length in H1. cbn [length] in H1.
  unfold shz0, Arr.u8ro, Mem.bytes_at. rewrite E2, repeat_length.
  split; [exact H0|]. split; [lia|].
  intros i Hi. rewrite (H i) by (rewrite length_app, repeat_length; cbn [length]; lia).
  rewrite nth_error_app1 by (rewrite repeat_length; exact Hi). reflexivity.
Qed.

Section WalkCB.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 128).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let Hret : ret_ok ra := cba_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HB0 : BRm mem ds := cba_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clearA mem := cba_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := cba_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 := cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 := cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSB : shbase_ok s6a_segs mem := cba_SB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSS : shz0 s6a_segs mem S dsl_SIZE := cba_SS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP : shz0 s6a_segs mem PB PBL := cba_SP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HTAB : trees_tab_shz mem := cba_TAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSLT : shz0 s6a_segs mem LT 1144 := cba_SLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSDT : shz0 s6a_segs mem DT 120 := cba_SDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

(* ---- the walk's invariants ---- *)
(* what the loop writes: the state and the pending buffer; the prologue also writes its frame *)
Definition GI : franges := [(S, 5968); (PB, PBL)].
Definition GIF : franges := [(S, 5968); (PB, PBL); (SP, 128)].
(* U's PURE: the trees and the symbol buffer do not move *)
Definition PURE (s : deflate_state) : Prop :=
  PBB s /\ BINV PBL s
  /\ (forall t, tree_fc s t = tree_fc ds t) /\ (forall t, tree_dl s t = tree_dl ds t)
  /\ ds_lit_bufsize s = LB /\ ds_sym_next s = sn /\ arr_len (ds_pending_buf s) = PBL.
(* U's CI: m0 is the memory after the prologue *)
Definition CI (m0 m : word -> option byte) (s : deflate_state) : Prop :=
  BRm m s /\ trees_rod_clearA m /\ PURE s /\ agree_out GI m0 m.
(* the prologue's saves: ra and s0 - s11 *)
Definition FRMA (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + 120) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + 112) 8 (bv_unsigned (getr regs0 8)) /\ cell s6a_segs m (SP + 104) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + 96) 8 (bv_unsigned (getr regs0 18)) /\ cell s6a_segs m (SP + 88) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + 80) 8 (bv_unsigned (getr regs0 20)) /\ cell s6a_segs m (SP + 72) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + 64) 8 (bv_unsigned (getr regs0 22)) /\ cell s6a_segs m (SP + 56) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + 48) 8 (bv_unsigned (getr regs0 24)) /\ cell s6a_segs m (SP + 40) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6a_segs m (SP + 32) 8 (bv_unsigned (getr regs0 26)) /\ cell s6a_segs m (SP + 24) 8 (bv_unsigned (getr regs0 27))
  (* the prologue's spill of S, which END_BLOCK's flush reloads (16(sp)); its other spill, 8(sp), is read only on the
     slow paths of bi_valid's shadow check, which clear shadow never takes *)
  /\ cell s6a_segs m (SP + 16) 8 S.
(* the registers END_BLOCK's send reads, also live at the loop head *)
Definition EREGS (R : bvmap 5 word) : Prop :=
  getr R 11 = zw LT /\ getr R 10 = zw (S + 5940) /\ getr R 15 = zw (S + 5936) /\ getr R 13 = zw (S + 16)
  /\ getr R 16 = zw (S + 40) /\ getr R 28 = zw 2147450880 /\ getr R 2 = zw SP.
(* the loop's registers at its head (sx bytes of the symbol buffer done): EREGS, the dtree, sym_buf's and sym_next's
   addresses, and the shadow bytes of sym_buf, bi_valid, bi_buf and sym_next *)
Definition KREGSA (R : bvmap 5 word) (sx : Z) : Prop :=
  EREGS R /\ getr R 12 = zw DT /\ getr R 5 = zw (S + 5888) /\ getr R 30 = zw sx
  /\ getr R 18 = zw 65535 /\ getr R 19 = zw ((S + 5888) / 2 ^ 3 + 2147450880)
  /\ getr R 20 = zw ((S + 5940) / 2 ^ 3 + 2147450880) /\ getr R 22 = zw ((S + 5936) / 2 ^ 3 + 2147450880)
  /\ getr R 9 = zw 257 /\ getr R 31 = zw 16 /\ getr R 23 = zw 4
  /\ getr R 17 = zw (S + 5900) /\ getr R 29 = zw ((S + 5900) / 2 ^ 3 + 2147450880).
(* the pins for KREGSA: S = EVar 32, LT = EVar 37, DT = EVar 38, sx = EVar 41, SP = EVar 44 *)
Definition KPA : list (Z * expr) :=
  [(11, EVar 37); (10, EAdd (EVar 32) (ELit 5940)); (15, EAdd (EVar 32) (ELit 5936)); (13, EAdd (EVar 32) (ELit 16));
   (16, EAdd (EVar 32) (ELit 40)); (28, ELit 2147450880); (2, EVar 44); (12, EVar 38);
   (5, EAdd (EVar 32) (ELit 5888)); (30, EVar 41); (18, ELit 65535);
   (19, EAdd (EShr (EAdd (EVar 32) (ELit 5888)) 3) (ELit 2147450880));
   (20, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880));
   (22, EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880));
   (9, ELit 257); (31, ELit 16); (23, ELit 4); (17, EAdd (EVar 32) (ELit 5900));
   (29, EAdd (EShr (EAdd (EVar 32) (ELit 5900)) 3) (ELit 2147450880))].
(* the registers a site may change: all but zero, sp, gp and tp *)
Definition CLOBI : list reg :=
  [1; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* the shadow bytes every site reads, in any memory that agrees with the entry one outside GIF *)
Definition SHM (m : word -> option byte) : Prop :=
  shz0 s6a_segs m S 5968 /\ shz0 s6a_segs m PB PBL /\ shz0 s6a_segs m LT 1144 /\ shz0 s6a_segs m DT 120
  /\ shz0 s6a_segs m AddrA.d__length_code 256 /\ shz0 s6a_segs m AddrA.d__dist_code 512
  /\ shz0 s6a_segs m AddrA.d_extra_lbits 112 /\ shz0 s6a_segs m AddrA.d_base_length 112
  /\ shz0 s6a_segs m AddrA.d_extra_dbits 120 /\ shz0 s6a_segs m AddrA.d_base_dist 120
  /\ shz s6a_segs m AddrA.d_extra_lbits 116.

Lemma disj_GIF : forall P len, amem_rng P len -> 0 < len -> disj_franges GIF (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len HP Hl x Hx Hin. unfold GIF in Hin. cbn [in_franges] in Hin.
  assert (HF : amem_rng SP 128) by (pose proof HSPH; pose proof HSP47; unfold CB_FRAME6a in *; unfold amem_rng, SHB, HIGHMEM_LO in *; lia).
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold dsl_SIZE in HAS'.
  destruct Hin as [Hin | [Hin | [Hin | []]]].
  - apply (shadow_rng_apart S 5968 P len HAS' HP Hl x Hx). cbn [in_franges]. left. exact Hin.
  - apply (shadow_rng_apart PB PBL P len HAP' HP Hl x Hx). cbn [in_franges]. left. exact Hin.
  - apply (shadow_rng_apart SP 128 P len HF HP Hl x Hx). cbn [in_franges]. left. exact Hin.
Qed.

Local Ltac amem_lit := unfold amem_rng, SHB, HIGHMEM_LO; lia.

Lemma SHM_of : forall m, agree_out GIF mem m -> SHM m.
Proof.
  intros m Hag. pose proof HTAB as (_ & _ & T3 & T4 & T5 & T6 & T7 & T8 & _).
  pose proof HAS as HAS'. unfold dsl_SIZE in HAS'.
  assert (X7 : shz s6a_segs m AddrA.d_extra_lbits 116)
    by (eapply (shz_agree s6a_segs GIF mem m); [lia | lia | exact Hag | apply disj_GIF; [amem_lit | lia] | exact T7]).
  assert (X5 : shz s6a_segs m AddrA.d_base_length 116)
    by (eapply (shz_agree s6a_segs GIF mem m); [lia | lia | exact Hag | apply disj_GIF; [amem_lit | lia] | exact T5]).
  unfold SHM. split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HAS' | lia] | exact HSS].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HAP | exact HPBL] | exact HSP].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HALT | lia] | exact HSLT].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [exact HADT | lia] | exact HSDT].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [amem_lit | lia] | exact T4].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [amem_lit | lia] | exact T3].
  - apply shz_pre112; [left; reflexivity | exact X7].
  - apply shz_pre112; [right; reflexivity | exact X5].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [amem_lit | lia] | exact T8].
  - eapply (shz0_agree s6a_segs GIF mem m); [exact Hag | apply disj_GIF; [amem_lit | lia] | exact T6].
  - exact X7.
Qed.

(* the loop keeps the prologue's view outside GI: the frame, and the shadow facts *)
Lemma agree_GIF_GI : forall m0 m, agree_out GIF mem m0 -> agree_out GI m0 m -> agree_out GIF mem m.
Proof.
  intros m0 m H1 H2 x Hx. rewrite (H2 x), (H1 x); [reflexivity | exact Hx |].
  intros Hin. apply Hx. unfold GI, GIF in *. cbn [in_franges] in *. tauto.
Qed.

Lemma FRMA_keep : forall m1 m2 regs0, agree_out GI m1 m2 -> FRMA m1 regs0 -> FRMA m2 regs0.
Proof.
  intros m1 m2 regs0 Hag HF. pose proof HCF as (Hk & _ & _ & HdS & HdP). unfold CB_FRAME6a in *. unfold dsl_SIZE in HdS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  assert (D : forall a, SP <= a -> a + 8 <= sp -> disj_franges GI a (Z.of_nat 8)).
  { intros a H1 H2. unfold GI. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_cons; [cbn; lia|].
    apply disj_franges_nil. }
  destruct HF as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  unfold FRMA. repeat split;
    (eapply (cell_agree_out s6a_segs GI m1 m2 _ 8 _ Hag); [apply D; lia | lia | cbn; lia | eassumption]).
Qed.

(* U's PURE_send *)
Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof.
  intros s v l (P1 & P2 & P3 & P4 & P5 & P6 & P7) Hl Hr. unfold PURE.
  split.
  { unfold PBB in *. unfold send_bits, put_short, put_byte. destruct (Buf_size - l <? ds_bi_valid s); dsred; [|exact P1].
    rewrite !arr_len_set. intros i Hi. rewrite !arr_get_set.
    destruct (_ && _); [apply wrap8_range|]. destruct (_ && _); [apply wrap8_range|]. apply P1. exact Hi. }
  split; [apply send_bits_BINV; assumption|].
  split; [intros t; rewrite sb_tree_fc; apply P3|]. split; [intros t; rewrite sb_tree_dl; apply P4|].
  pose proof (sb_pbl s v l) as E. rewrite send_bits_shape in E |- *. cbn [upd4] in E |- *. dsred. rewrite E. tauto.
Qed.

Lemma PURE0 : PURE ds.
Proof.
  destruct Hok as (HBI & HPB & _).
  destruct HB0 as (_ & _ & _ & _ & Hlen & _).
  unfold PURE. split; [exact HPB|]. split; [exact HBI|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. exact Hlen.
Qed.

End WalkCB.
End FXG.
