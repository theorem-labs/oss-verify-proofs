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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6a_1 () := KReplay.lz_vm "##]&I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel9!s7$_outC>!smT4D17b3DUA3Tr23D6A?CompressBlk6a_13FXG6WalkCB3GIFC<!t1e;TreesApiF6a=trees_tab_shz!vH25Logic3and00C;!tGa7ShadowA4shz0!u<g6Segs6a8s6a_segs!yd>Z!y?I1!uZk3shz!xz~!xz$SHM!t}dLayoutA8amem_rng!{mY8DS!so%8dsl_SIZE!xMg8!vj%E19shz!sK%C46Stdlib9micromega9SatDivModCZ_mod_nonneg!s,&C5!sW&6ZArith6BinInt1Z2le!yE@1!s`<6modulo!sF<>pow_pos!tPEt!sB<3pow!}@84True00!s_<:pow!tG&K!sf72eq01!#5d;:comparison!t2>7!sL%eK!sm;4list01I!ws5:ZM!s1';!s|%!y2$00I!srA0K!sr56VarMap1t!uG/!x860I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!xy@CZ!sT$Checker_sou!vG?bool!#>x-!sF81I!{d;0!tZA=!tZ0C!yQ<4find!v^I5!#8W~kCB8disj_GIF!{1F6!sJF5!yPE3!sIE7!wH9or!#3`=3addK!#?g;1!#:;a=p_pending_buf!#:@o:shz0!#:A%=!x[y:shz_pre112K!vx;1!s@<2C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!zn~lkCB2GI!t0~lkCB4FRMA!xOg:!#GN&6a:call_frame!#HPr:CB_FRAME6a!#KM_;sub_franges!|r=sub!t4`6mapped!sjY7BitsLib3BRH!tT`Adisj!uc'_cons!#?uA2!#9H<prod!#9H>!sF$!#D?=of_nat!sf<3nat02!sEA!#<y6!#Ac:2!#9mC5Psatz!#8;7!sO82!tLN1!#Bi?3!sD@2!#9tE8!#9QD!vj=!#T}&2!skE4!tZF3!za`@!za0nil!st`<!st/!sp`4cellC!#Z;?;bv_unsignedC8!t:T8PropExec4getrK!#[NC!#:V8!#LZ$1!ub`>cell!s<%_out".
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
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_1 ()) [] "#$LFp%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1O1g002;Q10Q11Q!sD%O1pB1000g002]g003dS18p,3memf0O3p,4HTABg005G!s<%!sk$6eS19g007@S1:g008MS1;!sF%g009aS1<Q!to7:?S1=!s7'=!sC-=!s%$!u'$>O1S1?O1S1@O1S1AO1S1B!ty%!s$3Q!t57!s%$!sk$C!sV24S1DQ19Q1:Q!t|'!sh7=!s%4A!tM9!tO3!sV+!wJ&EO1S1F!sR'S1GO4S1H!tPF!su+!t\2C!tV;!t-%I!sr1!x`$S1JO1S1KO1S1LO4S1M!tNL!tQ+!wD:S1N!sc$!t/$OO4S1PQ!y+$:dS1Q!uWO!s+%@!s{%RO1S1SO1S1T!tB7U!sv-!sa%!w,$V!sH,WO4S1X!xWI!s/+S!t:5O1S1YQ!w|%Z!su$!uKM2Q!u>%[!s}9\Q!tt%]!ttR[O1S1^!sx7_!tw&`!twI!yf%!sp6!sV$AO1O4!soL2Q!wp7!sV$?!so+!uZG!{W/!{`2!sM+3!t85O1S1a!s,%bO!tT76O1S1c!tWK=Q!sm7!se$!woMa!sh3!sl+O2!s$%S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2S1kg00<0S1lf3O1f0Q1DQ1k!u=$HQ1jQ1lf7!s>%!s5%9Q1MQ1iQ1lf;!s>%!s5%9Q1PQ1hQ1lf?!s>%!s5%9Q1XQ1gQ1lfC!s>%!s5%9Q1ZQ1fQ1lfG!s>%!s5%9Q1]Q1eQ1lfK!s>%!s5%9Q1`Q1dQ1lfO!s>%`Q1dp,3HASg00=SS1mp,1Sg00>dO2g00?lS1nQ1;Q!#9c'SQ!{|$g00ACS1op,2LT!w+'!#6N%pO2S1qg00B4S1rg00BPS1s!sP$O2Q1rQ1sQ!sK%t!s4%g00BnS1u!ss&pO2O2!#;5$!s+%S1vQ1op,1S!t8$5O1S1wO2S1x!sf%p,1S!t$,w!s1,u!sZ%w!sw5yg00CNS1zQ1p!s{$!yh%FO1S1{O1S1|O1S1}O2S1~g00D6S20!u-+21!t/'}O2Q!s?$g00DRS22!su$}O2S23!tA'S24!s/'5Q1tg00DoS26g00EKS27!sX%f1O3pB0000i202HapB0120S28Q1tQ26!t>&!s{,pB1!sF$9Q!u93!}?+!}9+S2:O1S2;O1S2<O2S2=Q!u8+2<!u8'Q!u3%!sH%>!u3,?!s/'@!tY&!u%%2<!u%,!t{'A!t{1>!t{3B!t{'cO2S2C!tT,1c!tT2!sH%D!tT,E!s/'F!tT01c!tT5G!tT1D!tT3H!vQ-{O1S2IO2S2J!v2-I!v23!sH$K!t\,L!s/'M!v21I!t\5N!t\1K!t\3O!{@$2D!{^%S2P!{9'2D!|<$t!{2-!sL'!{322Qf2g00EoS2Rg00FIg00Fo!zl'O2Q21eS2SO1S2TQ2Lf5Q!s3%UQ2Ef8!s3&VQ2?f;!s3&WQ24g00GPS2Xg00H0S2YO1g00H\S2ZQ!s3&I<S2[g00IZS2\!s8$J8S2]Q!s3'VS2^g00K:S2_!s;'KeS2`g00LDS2aQ2ag00LdS2bg00MDS2cQ2\g00MoS2dQ2\Q1sO2S2eg00NRS2fQ!s<&\O2S2gO4g00O9S2hO7S2ig00OYQ!t9&Q2bO2S2jg00P;f0f2Q!v:$PmS2kg00QMS2lO2g00QmS2mQ!s;$RGf0f!vN$lO3dg00S3!tR%f1O3O4S2ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!x%'!t}$of0i247__arith!sG$4i257__sat56!s7$5i26!s7&4!s7$6i27!s7&2!s7$7i28!s7&0!s7$8i29!s7%48!s7$9i2:!s7&9!s7$:!sN';!s_&1!s7$;!sv'<!s=&3!s7$<!tF'=!s=&5!s7$=!tn'>!s=&7!s7$>i2?!s7&!tL%?Q1qQ1vQ1xQ1yQ1~Q25Q28Q29Q2=Q2@Q2AQ2BQ2CQ2FQ2GQ2HQ2JQ2MQ2NQ2OQ2PQ2QQ!zd$Q!z]$Q!zV$Q!zO$Q2X!z8$Q!z@&Q2[!xY&!z1%Q2^!xl,`Q!yu$Q2bQ!yk$Q!y[$SRS2p!y['WO2S2qO4Q2hO7Q2jQ2n!u9$!v=%!w5%3!~f&1WO2f!w7%!w_%!v4%!w|%!v%%!wD&!s+$:!s8-;!sJ-<!s\-=!sn->!s+$?S2rfRg00T9S2s!#<V$!vm~!vmBg00UaS2t!vr7g00VES2u!w69i!wP@g00ViS2v!w[$gQ2qO3S2wQ!~;,!#LV=!s%8=!s%@|!#Ch6!s$CS2xO2S2y!y3&O7Q!ub;!z1@!uFw!s%5!sb/K!uRE!s$IS2zO2S2{!w^$g!|3+!ue@wQ2fg00WL!us-pO2Q11Q2;O1O3S2|!vp+!}%=g00WoS2}Q19Q2oQ1rg00XIS2~!{x%O2S30Q2xO2O2Q19Q1rQ2zQ1\!#C|$30Q2>!#I0$!}f~!}f&Q1m!tb'eQ2rO4f6O;!#NK$!#GN&O4Q!#Gg1TQ1U!~7~!~7E!#5~B!}A-UO2S31!wz&S32!#5|;!#;/%!sV$3!w?~!w?'2rfSQ2s!vi~!viJ!#5u7!#34:32!wBBvQ2\Q31!#5k$34!wP$!#43b!}y$!x3+!sSA!tA&!}\GQ!}W%3!xj$2~!wP%O2S35!}R5U!}R&5!}R~!}R8U!}R/?!}R+!}9&O4g00XfS36!#V1$fU!#Pq'!#761!s+'2:!#6$537!#WY,fUg00YAS38p,1pO1p,3PBLO4S39!sJ-!#S</!#8D45!t25:O4S3;!si1DT!#\;$3<!s>-Q1NQ1OO4S3=!s<0IQ1!tU$>!s<0!#:=1!#`++3?O4S3@!sS0UQ!s<%A!s<0!#]h%3B!s<0!#_w%3C!w9&U!#5e&S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2g00ZNS3M!#6?/!wl%37fTQ2s!s2'2!#6N~!#6Nb!#EI&37O2!#EFH37!|2~!|2+O4p,3HSSO9Q36Q39Q3LQ!w33Q!{01!w;$!s:2p,3HAPp,4H!{Q$!sz$P!sz&;Q3K!sz4!{e%3:!x0&!s3%p,4HALT!x6~!x6m:!x6L:!x6~!x604HSLT!w;&<Q3J!w;7DTQ1G!w;'!s3$!w;$D!w;~!w;m1GO2S3N!#NnIG!#Nn~!#Nn'3O!wA&D!wA'=Q3I!|R51NQ1O!|I%!s1$!#@@~!#@@o!#DYLNO2S3P!#JGH!#@u$P!sa'OO2S3QO3S3R!#A$m!tZI!tA&!#A$M!#Fi%N!#@b$2~!#<_%2S3S!#A04!sL&3S!#A0~!#A06!tb%e!~7~!~7f3Q!~+JO!#6D~!#6D+fD!}|&>Q3H!}|6IQ1!#;G%!s1$!}|~!}|~!}|@IO2S3T!}|OT!sa'LO2S3UO3S3V!}|n!tZI!tA&!}|UI!}|,I!u9&W!}|5!sL&3W!}|~!}|8!tb%!}|~!}|hU!}|JL!}|~!}|/H!}|&@Q3Gg00[fS3XfUQ1\g00]IQ2m!zn$\Q1\O3!s4-UO3Q2R!s4%O2O3f1O4!sn$AQ3FQ!si%Ug00]c!s['U!si0U!si0U!si$0!si&BQ3E!#3W5_!#Bn&!s1%!#3W~!#3W~!#3W=_O2S3Y!#3WNYQ3NO3S3Z!#3Lm!tOI!tA&!#3LT_!#3L+_!#E~%[!#3L4!sL&3[!#3L~!#3L6!tb%eQ3OO4f4!|'&CQ3D!zP6Y!zP,Y!zP~!zP~!zPCYO2S3\!zPO\!zP&]!zPn!tOI!tA&!zPUY!zP,Y!zP&^!zP5!sL&3^!zP~!zP8Y!zP/<O9f1O4!s$5Q1lfUO1ei2@2X!sk%@i2A2X!t7%Ai2B4HAS'!s4$Bi2C3_H1pB012Ci2D2T8!s2$Df1f0O2n20110!s#$12!s/&i2E1H!sK$Ei2F2T7!s2$F!sW=!sR'G2T6!s2$G!sREH2T5!s2$H!sREI2T4!s2$I!sREJ2T3!s2$J!sREK3_H!s3%K!sSEL2_!v3%L!sR'1!sR62!sR$M3Hag!sS$Mi2N1m!s1$No").
Qed.

(* the loop keeps the prologue's view outside GI: the frame, and the shadow facts *)
Lemma agree_GIF_GI : forall m0 m, agree_out GIF mem m0 -> agree_out GI m0 m -> agree_out GIF mem m.
Proof.
  intros m0 m H1 H2 x Hx. rewrite (H2 x), (H1 x); [reflexivity | exact Hx |].
  intros Hin. apply Hx. unfold GI, GIF in *. cbn [in_franges] in *. tauto.
Qed.

Lemma FRMA_keep : forall m1 m2 regs0, agree_out GI m1 m2 -> FRMA m1 regs0 -> FRMA m2 regs0.
Proof.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_1 ()) [] "#'|tp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1!t7$;Q1;g00^=Q!t:$:?S1<!t1$!t%&=O1S1>Q1:O2g002]g00^iS1?f2f1O3g00`KS1@f3f1O2p,3HCFg00aop,1Fp,3memp,1Sg00YAS1Ap,1pO1p,3PBLp,2spg00cIS1BO7g006eS1CQ1Cg00B4S1DQ1B!sK$O2Q1D!sU'DRS1Eg009aS1F!tw/GQ1FQ1<!s%1!sB&HO1S1IO1S1J!s7%KO2S1LO2S1MO2S1N!tD%ddS1Op,1Fg00emS1P!tC$Q1BO2S1QQ1BO3S1R!sR%fJ!uU%Q!s?+S!s?%WoS1TQ1Dg00XIS1U!uv&>dO2S1VQ1Q!uE,p,1SO2O2S1WQ!sZ$Q1UQ!vD1O2S1X!s[0!sG+!s`%YO2S1ZO2S1[O2S1\Q1@f5f4O2f0Q1NQ1\Q1CQ1RQ1[Q1@f9f8!s@%!s7%CQ1SQ1ZQ1@f=f<!s@%!s7%CQ1WQ1YQ1@fAf@!s@%WQ1Yp,3HLbg00gN!xQ%1Sp,1p!t{&4!s_$C!ut%BPS1]!uY%S1^!uT$VQ1L!u,%_!sP+Q1]!uI-!s7$X!sM+`!sJ$T!sc'!sM2!v^'!sK$!x#$Q!w6%Q!y1&!s%%!{%$aO1S1bO1S1cO1S1dO2!sK$!|C$eO3!siB2!yg'!s2/!s~$fO1S1gO1S1h!|g%O1S1i!s1'O2Q1G!t+A<Q!sU1FQ14O1O3!sW+!x~13O2!s$%S1jO2S1kQ1@fFfE!wi%_Q1k!t;$`Q1jQ1@fJfI!s@%`Q1jg00IZS1l!v\$!{C'!tW%8!u/%mO2S1nf0O2S1o!zO%f1Q1eO2!}@&S1pg00hPS1q!vD;!s+%!v++!v4,rg00i_S1sg00j?Q1lQ1lO2S1tg00j_!s6%!ue34g00GPS1uQ1tO1S1vO3f2g00k?g00k_S1wQ!s%7g00l>S1x!tK,y!s,%zO1S1{O1S1|O1S1}g00ACS1~p,2LTQ1GO2S20!zT%!s9$!z%&]!sA&1!s4%g00BnS22!s\,O2!#6O$!#6U%23g00CNS24Q1GQ1KO2S25g00D6S26!su,7!t''KO2Q!s?&L!sq'S28!s/'9Q21g00DoS2:g00EKS2;!t#%f1O3pB0000i202HapB0120S2<Q21Q2:!t-'L!tn-!sF$=Q1~!x/%eO2S2>Q!}X&]!s7$!s1&22!sI+!uV3?Q!uQ&!#6r$gO1S2@O1S2AO2S2BQ!uQ+2A!uQ,EQ1G!s7$S2C!u\,D!s/'E!u&&!uR%2A!uR,!uL'F!uL0!sk,!uL'G!td-7O1S2HO2S2I!t\-H!t\3!sH$J!t\,K!s/'L!t\1H!t\5M!t\1J!t\3N!t\-JO1S2OO2S2P!t\-O!t\3!sH$Q!t\,R!s/'S!t\1O!t\5T!t\1Q!t\3U!x`$2D!{L'V!{L+DTO2Q!{A'!xc$!sL'!xd3Wp-0!s%%!}d'!s%+sg00H0S2Xg00l]S2Yg00mIS2ZQ1lg00n2S2[!sO$zO2Q!s<$Q!s7&yO2S2\!s4'xO2O3O3g00n[S2]O2Q1sQ2XQ2Y!s\1{!sm,!sb+wQ!~P$!sg$Q!sb%uQ2XO1O3O3S2^g00H\S2_!s:$g00oGS2`!si$`!tt%oeS2aQ1lf4O2f2g00I<S2bQ1lO1O4f1Q!sT-Q!s>&f5Q!sY%5O2O4f3!s>'O4O4g00J8S2c!s7$g010CS2dg00K:S2e!s;&0KeS2fg00LDS2gQ2gg00LdS2hg00JVS2iQ!sQ&Q2fQ!sG$Q!sB$MDS2j!u+%ViS2k!s1$10gS2!wV%3O2S2mg00MoS2n!s9$!~H$oO3S2pg00NRS2qQ!sT&!#7]'!#Ag$2rO1S2sO2S2t!u=$O9S2uO7g011JS2vQ2gO1Q2d!tj7Q!u%9Q!t|&11lS2w!v_$tQ!tg&mO2S2xO3S2yQ2qQ2mO4Q2uO7Q!t8Ag00VES2z!tTT!tF']O2S2{Q!u},!#D|%2S2|!tQ&g012OS2}!ss7f7O6!tsGUaS2~!tsVk!s+$|!t|'rO2O3S30!t~$y!vA+!si@t!sS$!uC'!t{DQ!vkX!v`/4O2!t;&S31Q!vV:8!vVF!tYe!{4&2S3!ta'!t^;9O6S33!ta/!wuWp!w20S34!sVA!x7&!{R'O7O8!s$,g00OY!sc,hO2S35g00P;f0f2g00EoS36g00PmS37g00QMS38O2g00QmQ!s8$RGf0f2O2Q38O3dg00S3!{[%f1O3O4S39i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__p!sl%9i2:4__p!sl%:i2;4__p!sl%;!#9b<DQ1Uf0!#5#$3:f4!#@?%Pf5Q1mO2f1!#J1%DQ1]f3O2f7O2!#Mw'f4!|Y$Q1Pf7!sU$!sd$f7f4!#Ji'!s^$7O2S3;f:!s:%3;f<!sk/6!tL$!sK%<!s:&7!t#$f6!#;~2!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f!#Eo$U!#EL%F!#Kc3!s%%5!#HH2O2Q1LO2S3=!sf+D!sf2I!#GO'3>!sU+?!sU'1S!uP$S3@!s@&A!#Qu%2DT!t[$p,1Sf>f<f=fDfIp,3HDTp,3HLTO>i2<7__arith!y^$<i2=7__sat48!s7$=i2>!s7&9!s7$>i2?!s7%50!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ai2B!s7&3!s7$Bi2C!s7&4!s7$Ci2D!s7&5!s7$Di2E!s7&6!s7$Ei2F!s7&7!s7$Fi2G!s7&!tx%G!xn,2Q1}O2S3B!#Q:$Q1DQ3@f2O2O2eQ1q!#L51Q1v!sX$Q20Q23Q25Q29Q2<Q2=Q2>Q2?Q2BQ2EQ2FQ2GQ2IQ2LQ2MQ2NQ2PQ2SQ2TQ2UQ2VQ!#B_>!s%$2^Q!#@m%!#@:0!#@@/4!#@@%6O2O4f2Q!#@pJ7!#@p4Q!#@k%!#>JV!#60&!#<i&2rO1S3CO2S3D!#>?H!t,BwQ1lQ3DQ2xO3S3E!#?AN!#9t^t!t1'!#9I0!t6:!#>W^32O3S3FQ2qQ3E!#>OG3D!#>O~!#>O6=O!#<lB:!#>L]!#?J<;!s|1!w,9!#=:CF!#=:=Q35Q3!#4`$!#4D$!#49$!#:\$!#;B$!#;:$6!#;N$!#;F&H4__x!s:%Hi2I4__x!sB%I!#;Z$!#;R$!#;JB!#;P&3:f5!#;F'6!#;F58O2S3Gf9!#;I/!sZ%Pf8!#;H,8!#;H+3G!#;4$!s0$>!s`%!#;,+f8!#;+qH!s+$I!#;873=Q3?Q3A!#bH$!#9l1!#6Z$!#6i%!#9w'H!#9w/@!#9l$!#9a$!#9V$!#9K$!#9@$!#95$!#9&$!#8w$!#8l$!#8a$!#8V$!#8K/3B!#bf3!#8F%g0133!#8h%O7O7g014AQ1?!s9%3S3Hei2J2H!#@|$Ji2K2H!#A>$Ki2L1!#ZZ$L!xF$oQ1pQ3H!vf4LQ1Cg015KS3Ig008MS3JfOQ1UQ1nQ3>O2S3KQ1|g016MS3LQ19g0177S3MfMg0188S3NQ1>Q1FQ13O1g018[S3OO3S3PO2O2O5!xc$IQ!s}-!#`q2H!#>h&Q!s,%RO2S3SQ1|Q!t?$Q3MfMQ!t5&eQ!t'%T!t'G2sO1S3U!t,'VO2S3W!s~9!#\d$4O1S3XO1!t3&Y!t3G3CO1S3ZO1S3[!t6%\O2S3]!t6<2Q3XO1S3^!t6+_!vHHfO1S3`!uC'aO2S3b!uC>3XO1!t0+c!t0Bc!s{%dO2S3e!s{<b!sv+f!u$D3^!tx'gO2S3h!w=?a!tx-i!t$?8O1S3jO2S3k!sv;3`!sq+l!sq>3QO1S3mO2S3n!ti<g!sq+o!sq?[O1S3pO2S3q!td<!y6$r!st&s!st<!wG$t!xD?C!vJ-u!sn;2HO2S3v!t\<U!si+w!si;3rO2S3x!tY>2s!tY-y!sn&!wz56O1S3zO2S3{Q1|p,1SO5!sS$!s$6Q1@fOfNO2fK!sp&QQ3K!tR0OQ!#3_4RQ!#351PQ!#3#4RQ!~Z2PQ!~?5RQ!}o2PQ!}T5RQ!}/2PQ!|o5RQ!|W2PQ!|D5RQ!|#2PQ!{g5RQ!{T2PQ!{A5RQ!{-2PQ!zs5RQ!z`2PQ!zJ5RQ!z?2PQ!z#5RQ!yt2PQ!ya5RQ!yV2PQ!y>2RQ!y'H!sw'S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV6S!xV3Q!xV3S!xVEQ1@fSfRO2f0!s[&U!x\3S!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\6V!x\3T!x\3V!x\G!su'W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/6W!x/3U!x/3W!x/CQ1@fWfV!}c-Y!x53W!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x56Z!x53X!x53Z!x5E!ss'[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`6[!w`3Y!w`3[!w`AQ1@f[fZ!|m-]!wf3[!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf6^!wf3\!wf3^!wfC!sq'_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w96_!w93]!w93_!w9?Q1@f_f^!{w-a!w?3_!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?6b!w?3`!w?3b!w?A!so'c!vj3a!vj6c!vj3a!vj6c!vj3a!vj6c!vj3a!vj6c!vj3a!vj6c!vj3a!vj6c!vj3a!vj6c!vj3a!vj3c!vj=Q1@fcfb!{%-e!vp3c!vp6f!vp3d!vp6f!vp3d!vp6f!vp3d!vp6f!vp3d!vp6f!vp3d!vp6f!vp3d!vp6f!vp3d!vp3f!vp?!sm'g!vC3e!vC6g!vC3e!vC6g!vC3e!vC6g!vC3e!vC6g!vC3e!vC6g!vC3e!vC6g!vC3e!vC3g!vC;Q1@fgff!z3-i!vI3g!vI6j!vI3h!vI6j!vI3h!vI6j!vI3h!vI6j!vI3h!vI6j!vI3h!vI6j!vI3h!vI3j!vI=!sk'k!ut3i!ut6k!ut3i!ut6k!ut3i!ut6k!ut3i!ut6k!ut3i!ut6k!ut3i!ut3k!ut9Q1@fkfj!y=-m!uz3k!uz6n!uz3l!uz6n!uz3l!uz6n!uz3l!uz6n!uz3l!uz6n!uz3l!uz3n!uz;!si'o!uM3m!uM6o!uM3m!uM6o!uM3m!uM6o!uM3m!uM6o!uM3m!uM3o!uM7Q1@fofn!xG-q!uS3o!uS6r!uS3p!uS6r!uS3p!uS6r!uS3p!uS6r!uS3p!uS3r!uS9!sg's!t~3q!t~6s!t~3q!t~6s!t~3q!t~6s!t~3q!t~3s!t~5Q1@fsfr!wQ-u!u+3s!u+6v!u+3t!u+6v!u+3t!u+6v!u+3t!u+3v!u+7!se'w!tW3u!tW6w!tW3u!tW6w!tW3u!tW3w!tW3Q1@fwfv!v[-y!t]3w!t]6z!t]3x!t]6z!t]3x!t]3z!t]5!sc'{!t03y!t06{!t03y!t03{!t01Q1@f{fz!ue-}!t63{!t66~!t63|!t63~!t63!sa&p+01@!sd3}!sd2!sK&!sg,Q1@!s:$f~!tx,p+01B!sp2!s_&!ss4C!ss/S3|g00XfS3}!sH0K!sp3B!#xO%S3~!us-!sT&S!sT6T!sT$40O5S41!sW3W!sW6Y!sW%2O5S43!sW3]!sW6_!sW%4O5S4!ta4b!sW6c!sW%6O5S47!sW3e!sW6f!sW%8O5S49!sW3h!sW6i!sW%:O5S4;!sW3k!sW6l!sW%<O5S4=!sW3n!sW6o!sW%>O5S4?!sW3q!sW6s!sW%@O5S4A!sW3t!sW6!~-$S4BO5S4C!sW3v!sW6!{x$S4DO5S4E!sW3x!sW6!zQ$S4FO5S4GQ3|O2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2g0197S4SQ3JQ1?p+01Dp!z~/~p+01AfdQ3K!$HAdf2Q36g00FIg00Fo!$l+&O2Q27eS4TO1S4UQ2Rf5Q!s3%VQ2Kf8!s3&WQ2Df<!s3&XQ28Q1l!$bu&!$Hz+aQ1lf1O2S4Y!$Gy+!$F[D2m!$F[$4ZQ2q!$DF%4Z!$[w%3>O2O3S4[!$Ef'!$@>>!$?5%1Pf0!$_w$4\Q1UQ4\!$9M$4]O2!$=`$f0!$ri$1!$<F,F!$<$,A!$<L,!$<^`!x$dQ!w^$Q!wW$Q!wP$Q!wI<!w?L!w'%[Q2oO3S4^!$Jt0!w%HUQ4!$pu$f0!vs~!vs9O3!vu}!$E}&!vx>!$K'mx!$O61!$I}83O6O7S4_!$J$+!$L$D!|@+!$IZG9!um'!$H?$mf0!$HP$S4`!$HP$Q1UQ1Pf1!|e&a!|_&b!$qW/!$GG$9f0Q1M!$Fe$+01LO3S4c!t@$!|v~!|vU4Q1GQ3jO2S4d!$t|+3j!$t|1!sH%e!$t|'4f!s/'g!$t|/3j!$t|34h!$t|/!sk,!vE$0S4i!zU?4f!zU$Kf;!#6v%jQ2Df?!s3&k!~`F!$VmVmQ2qg00WLS4!$Z&$!$k}$GO2S4mQ11Q2@O1O3!$gF&4n!zRI!#3i$!sy%4mQ19O3S4o!z`J!#3y$f0Q2CO2S4p!#4-&b!$}}$!vv2!#45&p,5HSP47O2S4q!su$<i2M!$^I%!t:%M!y^-!zNr!t-%i2N!t?%6!$a:$N!u1&3KQ1}!u1&efaO<Q3}Q41Q4RQ!#>N6SQ1|Q40!#>N'S!#9L~!#9L\!#=W8R!#=W$r!#9TN!#=M+RO2S4s!#=M~!#=M~!#=Mxr!#=M%t!#=MXs!#=M~!#=M~!#=Mw!#<DQr!#<DV!#<3-4a!{;&u!#<%6Q!#;p~!#;pY4dQ4gQ4hQ!#:NHQ4j!w\$!#:@\!#9KK!{g$!#9=O!#93+u!#938Q!#8z&!s+$!#8o~!t-,!#8d'S!#8d-]!#8d%3Q4Q!#8d7WQ1|Q42!#8d'W!#8d~!#8drV!#8d$v!#8dXVO2S4w!#8d~!#8d~!#8dxv!#8d%x!#8dXw!#8d~!#8d~!#8d~!#8dJv!#8df!{;$y!#8d~!#8d~!#8d~!#8dPx!#8d]y!#8d~!#8dYW!#8d-Y!#8d%5Q4P!#8d7]Q1|Q44!#8d']!#8d~!#8dr\!#8d$z!#8dX\O2S4{!#8d~!#8d~!#8dxz!#8d%|!#8dX{!#8d~!#8d~!#8d~!#8dJz!#8df!{;$}!#8d~!#8d~!#8d~!#8dP|!#8d]}!#8d~!#8dY]!#8d-U!#8d%7Q4O!#8d7bQ1|Q46!#8d'b!#8d~!#8dra!#8d$~!#8dXaO2S50!#8d~!#8d~!#8dx~!#8d$51!#8dW50!#8d~!#8d~!#8d~!#8dJ~!#8df!{;$2!#8d~!#8d~!#8d~!#8dO!{g%!#8dX52!#8d~!#8dYb!#8d-Q!#8d%9Q4N!#8d7eQ1|Q48!#8d'e!#8d~!#8drdO2O3S53!#8dXdO2S54!#8d~!#8d~!#8dw53!#8d%5!#8dX4!#8d~!#8d~!#8d~!#8dI!{,+!#8d_!{;$6!#8d~!#8d~!#8d~!#8dP5!#8d]6!#8d~!#8dYe!#8d-M!#8d%;Q4M!#8d7hQ1|Q4:!#8d'h!#8d~!#8drg!#8d$7!#8dXgO2S58!#8d~!#8d~!#8dx7!#8d%9!#8dX8!#8d~!#8d~!#8d~!#8dJ7!#8df!{;$:!#8d~!#8d~!#8d~!#8dP9!#8d]:!#8d~!#8dYh!#8d-I!#8d%=Q4L!#8d7kQ1|Q4<!#8d'k!#8d~!#8drj!#8d$;!#8dXjO2S5<!#8d~!#8d~!#8dx;!#8d%=!#8dX<!#8d~!#8d~!#8d~!#8dJ;!#8df!{;$>!#8d~!#8d~!#8d~!#8dP=!#8d]>!#8d~!#8dYk!#8d-E!#8d%?Q4K!#8d7nQ1|Q4>!#8d'n!#8d~!#8drm!#8d$?!#8dXmO2S5@!#8d~!#8d~!#8dx?!#8d%A!#8dX@!#8d~!#8d~!#8d~!#8dJ?!#8df!{;$B!#8d~!#8d~!#8d~!#8dPA!#8d]B!#8d~!#8dYn!#8d-A!#8d%AQ4J!#8d7qQ1|Q4@!#8d'q!#8d~!#8drp!#8d$C!#8dXpO2S5D!#8d~!#8d~!#8dxC!#8d%E!#8dXD!#8d~!#8d~!#8d~!#8dJC!#8df!{;$F!#8d~!#8d~!#8d~!#8dPE!#8d]F!#8d~!#8dYq!#8d-=!#8d%CQ4I!#8d7tQ1|Q4B!#8d't!#8d~!#8dq1!$#T%G!#8dW1dO2S5H!#8d~!#8d~!#8dxG!#8d%I!#8dXH!#8d~!#8d~!#8d~!#8dJG!#8de!{;%J!#8d~!#8d~!#8d~!#8dPI!#8d]J!#8d~!#8dYt!#8d-9!#8d%EQ4H!#8d7vQ1|Q4D!#8d'v!#8d~!#8dq2H!#8d$K!#8dW2HO2S5L!#8d~!#8d~!#8dxK!#8d%M!#8dXL!#8d~!#8d~!#8d~!#8dJK!#8de!{;%N!#8d~!#8d~!#8d~!#8dPM!#8d]N!#8d~!#8dYv!#8d-5!#8d%GQ3|!#8d7xQ1|Q4F!#8d'x!#\0~!#\0r!',:$5O!#\0XrO2S5P!#8d~!#8d~!#8dxO!#8d%Q!#8dXP!#8d~!#8d~!#8d~!#8dJO!#\0f!{;$R!#8d~!#8d~!#8d~!#8dPQ!#8d]R!#8d~!#8dYx!#8d-1O<!#8[7!%k7&!#8\'{!#8\~!#8\rz!#8\$S!#8\XzO2S5T!#8\~!#8\~!#8\xS!#8\%U!#8\XT!#8\~!#8\~!#8\~!#8\JS!#8\f!{;$V!#8\~!#8\~!#8\~!#8\PU!#8\]V!#8\~!#8\Y{!#8\-0O<O4!s$;!%}]%Cp+01BO2ei2O3C1!z4%Oi2P3C1!ul%Pf1f0O2n21010!s#$12!s/&i2Q1H!sK$Qi2R3C1!',%$R!sX+1!sX3!sS'S3C1!',J$S!sSET3C1!s3%T!sSEU2C!'4%$U!sREV2C8!s2$V!sREW2C!'55$W!sREX2C!'5o$X!sREY2C!'6]$Y!sREZ2C!wg%Z!sRE[2C!x-%[!sRE\2C!x$%\!sRE]2C!x#%]!sR=i2^1!zo%^i2_2_!y:%_i2`4HPB'!s4$`!se'0!t9<a3HS!sS%a!sS?212QQ1@fDfC!{-$b3HdP!s]$bi2c3HdS!s3$c!sj+0!t?;d3_H!s3%d!sSC!uH%!syEe2Hk!s2$e!sR?2!sR$f2HF!sR$fi2g3Hag!s3$gi2h5regs!sz%hi2i2m!wu%ii2j2m!wU%jo").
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
