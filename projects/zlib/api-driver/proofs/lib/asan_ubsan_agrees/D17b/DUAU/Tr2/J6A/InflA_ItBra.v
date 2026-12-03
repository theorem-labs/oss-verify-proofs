(*                           (           's speed job,            MINE           /          ):          's draft          plus
   PROOF-ONLY edits:     , lmemA_itcall's cell closer tries a cleared lia first (`first [clear; zl | zl]`, `first [clear - Hy Hin;
   zl | zl]`; the 3.9 s sentence is gone);     (decscan r17 SHADOW-SUM), tab_sh_apartA's ShC named the 11-15 static-table shadow
   end in decimal, now the AddrAU form of Hx'. Other decscan r17 hits are values, kept: the u16 bounds 2 ^ 16. Statements
   unchanged: kernel compare of every closed name both ways and eq_refl of every Definition body against the draft. *)
(*                             (file mtime): image size respelled to the     form `(AddrAU.img_hi - AddrAU.img_lo)` (                         ;
   as          's p1d InflCtx6a), was the addr! form (                        ). *)
(*     (                              ): the 11-15 decimal address literals named in          's ASan r2 forms (          p1r44 /
   p1shbfix rules): image range img_lo / img_hi, the static tables' shadow offsets; values (u16 bounds, mode numbers) kept. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {'REVIEW': 3, 'COMMENT-ADDR': 4, 'ADDREVAL': 1}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                   (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (pkg19's             has every changed line,              every number in the image's range); and by hand, not in              the proof that rebuilds LMEMA takes the both record's new field la_leftc (one more name in the destruct pattern, one more bullet); and the numbers that follow from inflate_table's frame on the both image (Callee6ia.ITFR_a = 256, so ITSTK_a = 4528: the ASan text's 4496 / 562 / 1486 / 11888 are 4528 / 566 / 1482 / 11856 here). Comments below are the ASan text's and may name ASan numbers. *)
(*                    the      tree's InflA_ItBra (md5                                 ) with its inflate_state numbers moved to zlib 1.4 (state 7176; work S + 808; codes S + 1384; next S + 160; lens S + 168; lenbits / distbits S + 136 / 140; the static tables' shadow SHB + 19012 .. 19056 on the dsl image); no input-pad, no LENS-bound change; zlib 1.4's two
   new layout fields reqwrap / reqbits carried across the call like every other scalar; the scalars' conjunction is
   split without `split` on the `cell` equations (that ran to 24 GB) *)
(* reloc14 350e6f0079b8f510bd0bd5e2f4a2f20c *)
(* ASan inflate() G4 (       ,           ): the bridge from ASan inflate_table's footprint-form contract
   (                            ) to G4's call hypothesis itcall_ia (              ), the LMEMA twin of
   J6BA/IbA_TabBra. HP is J6A/ItRec6a.itb_mem at the callees' sp ca_CSP; the scratch ranges are fake_out L.
   - lmemA_itcall: LMEMA after the call, for the state with the results (it_state: next, lenbits / distbits, codes,
     work), over the call's write set fake_out L ++ stk_out CSP ITSTK_a ++ the three state areas. The scalars are
     rebuilt field by field (next and the bits field from the call's cells, every other field across the change).
   - ia_fkapart v L: the fake region and its shadow lie apart from every range LMEMA reads but the hbuf frame's shadow
     (ia_rdn), from inflate()'s frame and from the callees' stack and its shadow (the whole-call composition's fact, as
     J6BA's ib_fkapart). r1 (          item 2): the hbuf frame NF is a class-0 fake frame when use-after-return is on
     (inflate()'s prologue calls __asan_stack_malloc_0(64)), so its shadow is no longer asked to be apart; the bridge
     keeps it through inflate_table's fk_keep_out when NF lies in a fake block of LB (NFB).
   - itcall_ia_of_itable: itcall_ia v (itb_mem AHEAPa L RNG st LB CSP) RNG from itable_run6aF, under itb_cst, itb_fp,
     "ca_SCR v covers fake_out L but the hbuf frame's flag-pointer word" and ia_fkapart v L (IbA_TabBra.itcall_ib_of_itable's
     twin). r2 (g-residue       , for the G6 top): SCR was ca_SCR v = fake_out L; the word [NF + 56, NF + 64) may now lie
     outside ca_SCR v, so the frame clause keeps it through fk_keep_out (NF in a fake block of LB), or it lies apart from
     the fake region (NFB's second case, which now also asks `disj_franges (fake_out L) (ca_NF v) IA_NFR`).
     ca_SCR v = fake_out L still meets SCR.
     r3 (KEEP, g-residue,          ): itcall_ia's keepA conjunct, from fk_keep_out (the live blocks and their fake
     frames' shadow) and from FFIX, DUA/FrameShA.frame_fixed_a's text over AHEAPa (the fake stack's fixed bytes), with
     the context's ca_L / ca_LB the call's L / LB (EL, ELB). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! (          ) *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6ia. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma in_franges_appA : forall (F1 F2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (F1 ++ F2) x <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F1 x \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F2 x.
Proof.
  induction F1 as [|[lo n] F1 IH]; intros F2 x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

Lemma nshz8A : forall P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) = n / 8.
Proof.
  intros P n H0 H8 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). Z.to_euclidean_division_equations; lia.
Qed.

(* a client range holds no shadow byte of another client range *)
Lemma no_shadow_inA : forall a0 n0 P L x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng a0 n0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L -> 0 < L -> a0 <= x < a0 + n0 ->
  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P L)).
Proof.
  intros a0 n0 P L x Ha HP HL Hx Hs. apply (ShadowSym.shadow_rng_apart a0 n0 P L Ha HP HL x Hs). left. exact Hx.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** the ranges LMEMA reads (InflMem6a.ia_rd) but the hbuf frame's shadow, in ia_rd's order (the last disjunct False) *)
Definition ia_rdn (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (a n : Z) : Prop :=
  (0 <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_frd v a n \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v + 112)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 7176) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v)
  \/ (exists P len, In (P, len) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_shz_rngs v) /\ 0 < len /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P /\ n = Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))
  \/ False.

Lemma ia_rdn_rd : forall v a n, ia_rdn v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n.
Proof. intros v a n H. unfold ia_rdn, ia_rd in *. tauto. Qed.

Definition ia_fkapart (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) : Prop :=
  forall a n, (ia_rdn v a n \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v) <= a /\ a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)
               \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK /\ n = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)
               \/ (a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) /\ n = Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) a n.

Definition it_areasA (S pb : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S + 808, 7160 - 808); (S + 160, 8); (pb, 4)].

Section BrA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Hypothesis DJF : ia_fkapart v L.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  Lemma ITSTK_eqA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a = 4528.
  Proof. unfold ITSTK_a, ITFR_a, Callee6a.AM_STK. reflexivity. Qed.

  Lemma stk_it_subA : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) x.
  Proof using C.
    intros x H. pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). rewrite ITSTK_eqA in H. unfold stk_out, IA_CSTK in *.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
    replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
    pose proof (nshz8A (CSP - 4528) 4528 ltac:(lia) Hm4 ltac:(lia) eq_refl) as E2. change (4528 / 8) with 566 in E2.
    pose proof (nshz8A (CSP - 16384) 16384 ltac:(lia) Hm0 ltac:(lia) eq_refl) as E3. change (16384 / 8) with 2048 in E3.
    rewrite E1, E2 in H. rewrite E3. cbn [in_franges] in *. lia.
  Qed.

  (** every range LMEMA reads is apart from the callees' stack and its shadow *)
  Lemma iaA_rd_cstk : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) a n.
  Proof using C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (ia_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (ia_CShi v C) as Chi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & Am_lf & Am_df & Am_or & Am_g & Am_v).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n Hrd x Hx Hin. unfold stk_out in Hin. cbn [in_franges] in Hin.
    unfold ia_rd, ia_frd in Hrd.
    destruct Hin as [Hin | [Hin | []]].
    - (* the callees' stack itself *)
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + unfold HIGHMEM_LO, IA_CSTK in *. lia.
      + pose proof (ia_d_fC v C). unfold IA_CSTK in *. lia.
      + exact (proj1 (ia_d_sZ v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sS v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sI v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sP v C x ltac:(lia)) ltac:(lia)).
      + exact (proj1 (ia_d_sW v C x ltac:(lia)) ltac:(lia)).
      + destruct H as (P & len & HinP & HL & -> & ->).
        assert (AmP : amem_rng P len).
        { unfold ia_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP];
                    [injection HinP as <- <-; first [assumption | apply Am_P; exact HL | apply Am_W; exact HL]|]).
          contradiction. }
        exact (ShadowSym.shadow_rng_apart (CSP - IA_CSTK) IA_CSTK P len Am_C AmP HL x Hx
                 ltac:(cbn [in_franges]; left; exact Hin)).
      + destruct H as [-> ->].
        assert (EN : Z.of_nat (nshz NF IA_NFR) = 8).
        { unfold IA_NFR. rewrite nshz8A by (Z.to_euclidean_division_equations; lia). reflexivity. }
        apply (ShadowSym.shadow_rng_apart (CSP - IA_CSTK) IA_CSTK NF IA_NFR Am_C Am_N ltac:(unfold IA_NFR; lia) x);
          [rewrite EN; exact Hx | cbn [in_franges]; left; exact Hin].
    - (* the callees' stack's shadow *)
      assert (HCL : 0 < IA_CSTK) by (unfold IA_CSTK; lia).
      destruct Hrd as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + rewrite ShadowSym.shadow_of_div in Hin. change (2 ^ 3) with 8 in Hin.
        assert (0 <= (CSP - IA_CSTK) / 8) by (apply Z.div_pos; unfold IA_CSTK in *; lia). lia.
      + assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
        exact (no_shadow_inA FA (sp - FA) _ _ x Am_F' Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_Z Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_S Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x Am_I Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x (Am_P ltac:(lia)) Am_C HCL ltac:(lia) Hin).
      + exact (no_shadow_inA _ _ _ _ x (Am_W ltac:(lia)) Am_C HCL ltac:(lia) Hin).
      + destruct H as (P & len & HinP & HL & -> & ->).
        pose proof (ia_sh_Cx v C P len) as Hx'.
        assert (HinP' : (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                        \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                        \/ (P, len) = (IA_ORDER, 38)).
        { unfold ia_shz_rngs in HinP. cbn in HinP.
          repeat (destruct HinP as [HinP|HinP]; [symmetry in HinP; tauto|]). contradiction. }
        specialize (Hx' HinP'). lia.
      + destruct H as [-> ->].
        pose proof (ia_sh_CN v C) as Hcn. lia.
  Qed.

  Lemma rd_stkA : forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a) a n.
  Proof using C. intros a n H x Hx Hin. exact (iaA_rd_cstk a n H x Hx (stk_it_subA x Hin)). Qed.

  (* a range LMEMA reads, apart from the state block, is apart from the call's write set *)
  Lemma rd_outA : forall pb a n, (pb = S + 136 \/ pb = S + 140) -> ia_rdn v a n ->
    (forall x, a <= x < a + n -> ~ (S <= x < S + 7176)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areasA S pb) a n.
  Proof using C DJF.
    intros pb a n Hpb H HS x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
    - exact (DJF a n ltac:(left; exact H) x Hx Hin).
    - apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (rd_stkA a n (ia_rdn_rd v a n H) x Hx Hin)|].
      apply (HS x Hx). unfold it_areasA in Hin. cbn [in_franges] in Hin. lia.
  Qed.

  (* a range inside the state block, apart from the three areas, is apart from the call's write set *)
  Lemma S_outA : forall pb o k, 0 <= o -> o + k <= 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (it_areasA S pb) (S + o) k ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areasA S pb) (S + o) k.
  Proof using C DJF.
    intros pb o k Ho Hk Hd x Hx Hin.
    assert (Hrd : ia_rdn v (S + o) k) by (unfold ia_rdn; right; right; right; left; lia).
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (DJF _ _ ltac:(left; exact Hrd) x Hx Hin)|].
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin];
      [exact (rd_stkA _ _ (ia_rdn_rd v _ _ Hrd) x Hx Hin) | exact (Hd x Hx Hin)].
  Qed.

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  (* membership in ia_shz_rngs by walking the list (cbn; tauto takes time exponential in the position) *)
  Local Ltac inshzA := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  (** LMEMA after inflate_table's call, for the state with the call's results *)
  Lemma lmemA_itcall : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M M' : word -> option byte) (pb : Z) (lenb : bool) (tbl wk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (nn nb : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> (pb = S + 136 /\ lenb = true \/ pb = S + 140 /\ lenb = false) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a ++ it_areasA S pb) M M' ->
    (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6ia.ITSTK_a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get tbl) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get wk) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (S + 160) 8 (S + 1384 + 4 * nn) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' pb 4 nb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_hbuf_sh ->   (* r1: the hbuf frame's shadow, from the caller *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_work (if lenb then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) tbl) nn) nb
                                  else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) tbl) nn) nb) wk)) M'.
  Proof using C DJF.
    intros w M M' pb lenb tbl wk nn nb HM Hpb HA HG Hinv Hstk HzS Hrt Cl Ct Cw Cnx Cbt Hput HNF.
    assert (Hpb' : pb = S + 136 \/ pb = S + 140) by (destruct Hpb as [[-> _]|[-> _]]; [left|right]; reflexivity).
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (ia_o_S v C) as OS.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    set (F := fake_out L ++ stk_out CSP ITSTK_a ++ it_areasA S pb) in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    (* a range LMEMA reads outside the state block keeps its cells *)
    assert (T : forall a (w0 : nat) v0, ia_rdn v a (Z.of_nat w0) ->
                (forall x, a <= x < a + Z.of_nat w0 -> ~ (S <= x < S + 7176)) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr HS Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (rd_outA pb a _ Hpb' Hr HS) Ha Haw Hc). }
    (* a cell inside the state block, apart from the three areas *)
    assert (TS : forall o (w0 : nat) v0, 0 <= o -> o + Z.of_nat w0 <= 7176 ->
                 disj_franges (it_areasA S pb) (S + o) (Z.of_nat w0) ->
                 cell s6a_segs M (S + o) w0 v0 -> cell s6a_segs M' (S + o) w0 v0).
    { intros o w0 v0 Ho Hw Hd Hc. apply (cell_agree_out s6a_segs F M M' (S + o) w0 v0 HA); [| lia | lia | exact Hc].
      exact (S_outA pb o _ Ho Hw Hd). }
    constructor.
    - intros x Hx. rewrite (HA x); [exact (Mrod x Hx)|].
      apply (rd_outA pb 0 AddrAU.img_hi Hpb'); [left; lia | intros y Hy; lia | unfold RODA_LO, RODA_HI in Hx; lia].
    - (* the scalars: next and the bits field from the call's cells, every other field across the change *)
      unfold isl_scalars, isl_layout, isl_vals in *. cbn [fields] in Msc |- *.
      destruct Msc as (Q0 & Q8 & Q12 & Q16 & Q20 & Q24 & Q28 & Q32 & Q40 & Q48 & Q56 & Q60 & Q64 & Q68 & Q72 & Q80 & Q88
                       & Q92 & Q96 & Q100 & Q104 & Q112 & Q120 & Q124 & Q128 & Q132 & Q136 & Q140 & Q144 & Q7144 & Q7148
                       & Q7152 & Qrw & Qrb & _).   (* zlib 1.4: reqwrap, reqbits end the layout (J6S/ISLayout) *)
      destruct Hpb as [[E Hl] | [E Hl]]; subst pb lenb;
        cbv beta iota delta [wset_s w_s iset_head iset_work iset_lenbits iset_distbits iset_next iset_codes
                             is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits
                             is_wsize is_whave is_wnext is_hold is_bits is_length is_offset is_extra is_lencode
                             is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_sane
                             is_back is_was is_reqwrap is_reqbits] in *;   (* zlib 1.4's two new fields too *)
        (* split the conjunction only: `repeat split` also tried eq_refl on each `cell` (an equation over rdn of the
           image's segments) and ran to 24 GB *)
        repeat (match goal with |- _ /\ _ => split | |- True => exact I end);
        (* every cell is picked by its ADDRESS, syntactically: an `exact` / `assumption` against a cell at another
           address makes the unifier evaluate rdn over the image's segments *)
        match goal with
        | |- cell _ _ ?a _ _ =>
          first [ lazymatch type of Cnx with cell _ _ a _ _ => exact Cnx end
                | lazymatch type of Cbt with cell _ _ a _ _ => exact Cbt end
                | apply TS; [first [clear; zl | zl] | first [clear; zl | zl]
                            | intros y Hy Hin; unfold it_areasA in Hin; cbn [in_franges] in Hin;
                              first [clear - Hy Hin; zl | zl]   (*      speed (              ): a cleared lia first *)
                            | match goal with Hq : cell _ M a _ _ |- _ => exact Hq end]
                | match goal with |- ?G => idtac "SC-LEFT" G end; fail ]
        | |- ?G => idtac "SC-NOTCELL" G; fail
        end.
    - cbn [wset_s w_s]. destruct lenb; exact Cl.
    - cbn [wset_s w_s]. destruct lenb; exact Cw.
    - cbn [wset_s w_s]. destruct lenb; exact Ct.
    - intros HW. cbn [wset_s w_s]. pose proof (ia_d_SW v C) as D. unfold sep in D.
      destruct lenb; (eapply cells_agree_out; [exact HA | apply (rd_outA pb WB _ Hpb');
                        [right; right; right; right; right; right; left; lia | intros y Hy; lia]
                      | lia | lia | lia | exact (Mwin HW)]).
    - cbn [wset_s w_c]. pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D.
      eapply cells_agree_out; [exact HA | apply (rd_outA pb I0 _ Hpb');
                                [right; right; right; right; left; lia | intros y Hy; lia]
                              | lia | lia | lia | exact Min].
    - cbn [wset_s w_c w_r]. destruct (Z.eq_dec (ir_put (w_r w)) 0) as [E0|E0].
      + intros i Hi. lia.
      + pose proof (ia_d_SP v C ltac:(lia)) as D. unfold sep in D.
        eapply cells_agree_out; [exact HA | apply (rd_outA pb P0 _ Hpb');
                                  [right; right; right; right; right; left; lia | intros y Hy; lia]
                                | lia | lia | lia | exact Mout].
    - cbn [wset_s w_c]. pose proof (ia_d_ZS v C) as D. unfold sep in D.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA.
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z0]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z8]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z16]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z24]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z32]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z40]|].
      split; [exists ma; split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Zm] | exact Zok]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z56]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z64]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z72]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z80]|].
      split; [apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z96]|].
      apply T; [right; right; left; zl | intros y Hy; zl | lia | zl | exact Z88].
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE in *.
        apply T; [right; left; unfold ia_frd; right; right; right; zl
                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rng v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd; destruct Ho as [Ho|[Ho|Ho]]; [left | right; left | right; right; left]; zl
                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl | exact Fsl].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mputc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mnextc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Moutc].
    - cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mretc].
    - (* b2, both image: left's frame cell (InflCtx6a.la_leftc), as the four cells above *)
      cbn [wset_s w_r]. apply T; [right; left; unfold ia_frd; right; left; zl
                                 | intros y Hy HyS; exact (proj1 (proj2 (ia_d_sS v C y HyS)) ltac:(zl)) | lia | zl
                                 | exact Mleftc].
    - (* the shadow facts: the state's from the call, the others across it, the callees' stack rebuilt *)
      destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk).
      assert (DS : forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len -> (0 < len -> amem_rng P len) ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl HAm. apply (rd_outA pb _ _ Hpb'); [right; right; right; right; right; right; right; left;
                                                               exists P, len; tauto|].
        intros y Hy HyS. exact (no_shadow_inA S 7176 P len y Am_S (HAm Hl) Hl HyS Hy). }
      unfold iashA.
      split; [exact HzS|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(inshzA) ltac:(lia) (fun _ => Am_Z)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' I0 NI ltac:(lia) Hn HA
                                  (DS I0 NI ltac:(inshzA) Hn (fun _ => Am_I)) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA
                                  (DS P0 NO ltac:(inshzA) Hn Am_P) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA
                                  (DS WB WN ltac:(inshzA) Hn Am_W) (Sw Hn))|].
      pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & _ & _ & Am_lf & Am_df & Am_or & _).
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA
                       (DS IA_LENFIX 2048 ltac:(inshzA) ltac:(lia) (fun _ => Am_lf)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA
                       (DS IA_DISTFIX 128 ltac:(inshzA) ltac:(lia) (fun _ => Am_df)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(inshzA) ltac:(lia) (fun _ => Am_or)) Sor)|].
      split.
      + exact HNF.
      + (* the callees' 16 KiB: the old lower part and the call's upper part *)
        unfold StackA.stk_shz0 in *. rewrite ITSTK_eqA in Hstk. unfold IA_CSTK in *.
        assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
        assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
        assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
        pose proof (nshz8A (CSP - 16384) 11856 HP0 Hm0 ltac:(lia) eq_refl) as N11. change (11856 / 8) with 1482 in N11.
        pose proof (nshz8A (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
        pose proof (nshz8A (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
        pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 ltac:(lia) ltac:(lia)) as E1.
        replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
        pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM.
        pose proof (shz0_split M' (CSP - 16384) 1482 566 Hm0 ltac:(lia) ltac:(lia) ltac:(lia)) as SPM'.
        replace (8 * (1482 + 566)) with 16384 in SPM, SPM' by lia.
        replace (8 * 1482) with 11856 in SPM, SPM' by lia. replace (8 * 566) with 4528 in SPM, SPM' by lia.
        replace (CSP - 16384 + 11856) with (CSP - 4528) in SPM, SPM' by lia.
        destruct (proj1 SPM Sstk) as (Lo & _).
        apply (proj2 SPM'). split; [| exact Hstk].
        apply (shz0_agree s6a_segs F M M' _ _ HA); [| exact Lo].
        rewrite N11. intros x Hx Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
        * apply (DJF (shadow_of (CSP - IA_CSTK)) (Z.of_nat (nshz (CSP - IA_CSTK) IA_CSTK))
                   ltac:(right; right; right; split; reflexivity) x); [| exact Hin].
          unfold IA_CSTK. rewrite N16. lia.
        * apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
          -- rewrite ITSTK_eqA in Hin. unfold stk_out in Hin. rewrite N4, E1 in Hin.
             cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [| lia].
             assert (AmT : amem_rng (CSP - 4528) 4528) by (unfold amem_rng in *; lia).
             assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
             apply (ShadowSym.shadow_rng_apart (CSP - 4528) 4528 (CSP - 16384) 11856 AmT AmL ltac:(lia) x);
               [rewrite N11; exact Hx | cbn [in_franges]; left; exact Hin].
          -- unfold it_areasA in Hin. cbn [in_franges] in Hin.
             assert (AmL : amem_rng (CSP - 16384) 11856) by (unfold amem_rng in *; lia).
             apply (no_shadow_inA S 7176 (CSP - 16384) 11856 x Am_S AmL ltac:(lia) ltac:(lia)).
             rewrite N11. exact Hx.
    - exact Hrt.
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - intros x Hx. exact (HG x (MmP x Hx)).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.
End BrA.

(** the bridge: inflate_table's footprint-form contract gives G4's itcall_ia, with HP the record's memory part at the
    callees' sp and the scratch ranges fake_out L *)
Section BrTA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
  Hypothesis ITF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6iaF.itable_run6aF AHEAPa.
  Variable L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
  Variable st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate.
  Variable LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Hypothesis CST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_cst L LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v) 4).
  Hypothesis FPK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_fp L RNG.
  (** r2: the scratch ranges cover the fake region but the hbuf frame's flag-pointer word *)
  Hypothesis SCR : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 56 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v) x.
  Hypothesis DJF : ia_fkapart v L.
  (** r1: the hbuf frame lies in a fake block of the list (use-after-return on), or its shadow is apart from the fake
      region (the real-stack frame); r2: in the second case the frame itself is apart from the fake region too *)
  Hypothesis NFB : (forall a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v <= a' < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_NFR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a')
                   \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v)) 8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_NFR).
  (** r3 (KEEP): the context's layout and live blocks are the call's; two heaps over one block list agree on the fake
      stack's fixed bytes (DUA/FrameShA.frame_fixed_a,          , spelled out over AHEAPa) *)
  Hypothesis EL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v = L.
  Hypothesis ELB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v = LB.
  Hypothesis FFIX : forall L0 RNG0 RNG1 st0 st1 LB0 (m m' : word -> option byte),
    AHEAPa L0 RNG0 st0 LB0 m -> AHEAPa L0 RNG1 st1 LB0 m' ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L0 + 88 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L0 + 97 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a))
    /\ (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS -> 0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c ->
          m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L0 c pos)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L0 c pos))).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  Theorem itcall_ia_of_itable : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v)) RNG.
  Proof using C FP ITF CST FPK SCR DJF NFB EL ELB FFIX.
    unfold itcall_ia.
    intros w M R ty lo codes nx bits pb ra HM HP Hput Ll Lc Lw AB HF2 HF4 G10 G11 G12 G13 G14 G15 G1 GRET Gpb Gnx Glo
           Gloc Gc GL15 GtyC GtyD Gbits Gnx0 Groom.
    cbv zeta.
    destruct HP as [Hheap Htlb Htle Htdb Htde Hstw].
    pose proof CST as [Ctp Clo Chi CSu Clb Cfk CSb CSf].
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_CSP v C) as (CQ1 & CQ2 & CQ3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (la_sh _ _ _ HM) as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
    destruct AB as (Bl & Bw & Bc).
    pose proof ITSTK_eqA as HK.
    unfold IA_CSTK in Am_C, CQ1.
    assert (Hm0 : (CSP - 16384) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (Hm4 : (CSP - 4528) mod 8 = 0) by (Z.to_euclidean_division_equations; lia).
    assert (HP0 : 0 <= CSP - 16384) by lia. assert (HP4 : 0 <= CSP - 4528) by lia.
    (* the callees' upper 4528 bytes: their shadow is zero, they are mapped and client memory, and in the footprint *)
    assert (Stk4 : stk_shz0 s6a_segs M CSP ITSTK_a).
    { unfold stk_shz0 in *. rewrite HK. unfold IA_CSTK in Stk.
      pose proof (shz0_split M (CSP - 16384) 1482 566 Hm0 HP0 ltac:(lia) ltac:(lia)) as SPM.
      replace (8 * (1482 + 566)) with 16384 in SPM by lia. replace (8 * 566) with 4528 in SPM by lia.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in SPM by lia.
      exact (proj2 (proj1 SPM Stk)). }
    assert (Map4 : mapped M (CSP - ITSTK_a) ITSTK_a).
    { apply (mapped_sub M _ _ _ _ (la_map_cs _ _ _ HM)); rewrite HK; unfold IA_CSTK; lia. }
    assert (Am4 : amem_rng (CSP - ITSTK_a) ITSTK_a) by (rewrite HK; unfold amem_rng in *; lia).
    assert (Fp4 : rng RNG (CSP - ITSTK_a) ITSTK_a).
    { apply (rng_sub RNG _ _ _ _ (fa_obj _ _ FP CS IA_CSTK ltac:(unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)));
        rewrite HK; unfold IA_CSTK; lia. }
    assert (Fs4 : rng RNG (shadow_of (CSP - ITSTK_a)) (Z.of_nat (nshz (CSP - ITSTK_a) ITSTK_a))).
    { pose proof (fa_sh _ _ FP CS IA_CSTK ltac:(left; unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)) as H.
      unfold IA_CSTK in H. rewrite HK.
      pose proof (nshz8A (CSP - 16384) 16384 HP0 Hm0 ltac:(lia) eq_refl) as N16. change (16384 / 8) with 2048 in N16.
      pose proof (nshz8A (CSP - 4528) 4528 HP4 Hm4 ltac:(lia) eq_refl) as N4. change (4528 / 8) with 566 in N4.
      pose proof (shadow_of_al (CSP - 16384) 1482 Hm0 HP0 ltac:(lia)) as E1.
      replace (CSP - 16384 + 8 * 1482) with (CSP - 4528) in E1 by lia.
      rewrite N16 in H. rewrite N4, E1. apply (rng_sub RNG _ _ _ _ H); lia. }
    assert (FsT : rng RNG (shadow_of AddrAU.d_inflate_table__lbase) (Z.of_nat (nshz AddrAU.d_inflate_table__lbase 352))).
    { pose proof (fa_shimg _ _ FP) as H.
      rewrite (nshz8A AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ltac:(lia) eq_refl ltac:(lia) eq_refl) in H.
      rewrite (nshz8A AddrAU.d_inflate_table__lbase 352 ltac:(lia) eq_refl ltac:(lia) eq_refl).
      rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *.
      apply (rng_sub RNG _ _ _ _ H); Z.to_euclidean_division_equations; lia. }
    (* next's and the bits field's cells, from the scalars *)
    assert (C144 : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx)).
    { rewrite <- Gnx. exact (isl_next s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)). }
    assert (Cpb : cell s6a_segs M pb 4 bits).
    { destruct Gpb as [[-> Eb] | [-> Eb]]; rewrite <- Eb;
        [exact (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM))
        | exact (isl_distbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM))]. }
    assert (Hpb2 : pb = S + 136 /\ (pb =? S + 136) = true \/ pb = S + 140 /\ (pb =? S + 136) = false).
    { destruct Gpb as [[E _]|[E _]]; [left | right]; split;
        [exact E | apply Z.eqb_eq; exact E | exact E | apply Z.eqb_neq; lia]. }
    assert (Bl' : forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens (w_s w)) i < 65536).
    { intros i Hi. specialize (Bl i Hi). change (2 ^ 16) with 65536 in Bl. exact Bl. }
    assert (Bw' : forall i, 0 <= i < 288 -> 0 <= arr_get (is_work (w_s w)) i < 65536).
    { intros i Hi. specialize (Bw i Hi). change (2 ^ 16) with 65536 in Bw. exact Bw. }
    pose proof (ITF L RNG st LB M R ty S lo codes nx bits pb CSP ra (is_lens (w_s w)) (is_codes (w_s w)) (is_work (w_s w))
                  G10 G11 G12 G13 G14 G15 HF2 G1 GRET ltac:(destruct Gpb as [[E _]|[E _]]; [left|right]; exact E)
                  CS1 CS2 CS3 ltac:(right; exact (ia_o_S v C)) (la_map_S _ _ _ HM)
                  ltac:(intros x Hx; apply (la_rod _ _ _ HM); unfold ROD6a_LO, ROD6a_HI in Hx; unfold RODA_LO, RODA_HI;
                        lia)
                  ltac:(rewrite HF4; exact Ctp) Clo Chi CQ3 CSu Map4 Hheap (la_rt _ _ _ HM) (la_inv _ _ _ HM) ZS Stk4
                  Hstw Am_S Am4 Htlb Htle Htdb Htde Clb Cfk CSb CSf Ll Lc Lw (la_lens _ _ _ HM) (la_codes _ _ _ HM)
                  (la_work _ _ _ HM) C144 Cpb Bl' Bc Bw' Glo Gloc Gc GL15 GtyC GtyD Gbits Gnx0 Groom (fa_img _ _ FP) FPK
                  Fp4 Fs4 (fa_obj _ _ FP S 7176 ltac:(unfold ia_objs; cbn [In]; do 3 right; left; reflexivity))
                  (fa_sh _ _ FP S 7176 ltac:(left; unfold ia_objs; cbn [In]; do 3 right; left; reflexivity)) FsT) as P.
    cbv zeta in P.
    destruct P as (R' & M' & MS & R10 & Hret & R2 & Rcl & Cl' & Ct' & Cw' & C144' & Cpb' & Lt' & Lw' & Bt' & Bw2 & Hok
                   & HG & HA & FK & Hheap' & Hrt' & Hinv' & ZS' & Stk' & Stw' & Tlb' & Tle' & Tdb' & Tde').
    exists R', M'.
    split; [exact MS|]. split; [exact R10|]. split; [exact Hret|]. split; [exact Rcl|].
    (* r1: the hbuf frame's shadow after the call: kept by fk_keep_out (a fake block of LB), or across the call *)
    assert (HNF : Arr.u8ro s6a_segs M' (shadow_of (ca_NF v)) ia_hbuf_sh).
    { pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & Shb & _).
      pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_am v C) as (_ & _ & Am_N' & _).
      assert (EN : Z.of_nat (nshz (ca_NF v) IA_NFR) = 8).
      { unfold IA_NFR. rewrite nshz8A by (Z.to_euclidean_division_equations; lia). reflexivity. }
      assert (KEEP : forall i, (i < 8)%nat ->
                M' (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i)) = M (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i))).
      { intros i Hi. rewrite !ShadowSym.shadow_of_div in *. change (2 ^ 3) with 8 in *. fold SHB in *.
        assert (SB : 0 <= ca_NF v / 8 + SHB + Z.of_nat i < 2 ^ 64) by (clear - CN1 CN2 Hi; unfold SHB, IA_NFR in *; Z.to_euclidean_division_equations; lia).
        assert (NW : ~ in_franges (it_areasA S pb) (ca_NF v / 8 + SHB + Z.of_nat i)).
        { pose proof (no_shadow_inA S 7176 (ca_NF v) IA_NFR) as NS. unfold it_areasA. cbn [in_franges].
          destruct Gpb as [[-> _]|[-> _]]; intros HH;
            (apply (NS (ca_NF v / 8 + SHB + Z.of_nat i) Am_S Am_N' ltac:(unfold IA_NFR; lia)); [lia|]);
            rewrite ShadowSym.shadow_of_div, EN; change (2 ^ 3) with 8; fold SHB; lia. }
        destruct NFB as [NFK|[NFD _]].
        - apply FK; [exact SB| exact NW|]. right. exists (ca_NF v + 8 * Z.of_nat i). split.
          + apply NFK. unfold IA_NFR. lia.
          + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. fold SHB. clear - CN3 Hi.
            Z.to_euclidean_division_equations; lia.
        - apply HA. change (Z_to_bv 64 (ca_NF v / 8 + SHB + Z.of_nat i)) with (Mem.wa (ca_NF v / 8 + SHB + Z.of_nat i)).
          rewrite Mem.wa_unsigned by exact SB. intros Hin. apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
          + exact (NFD (ca_NF v / 8 + SHB + Z.of_nat i) ltac:(rewrite ?ShadowSym.shadow_of_div; try change (2 ^ 3) with 8; try fold SHB; lia) Hin).
          + apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [| exact (NW Hin)].
            refine (rd_stkA v C (shadow_of (ca_NF v)) 8 _ (ca_NF v / 8 + SHB + Z.of_nat i) _ Hin).
            * unfold ia_rd. right; right; right; right; right; right; right; right. split; reflexivity.
            * rewrite ?ShadowSym.shadow_of_div. try change (2 ^ 3) with 8. try fold SHB. lia. }
      unfold Arr.u8ro in *. destruct Shb as (B0 & B1 & B). split; [exact B0|]. split; [exact B1|].
      intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd. change (Mem.wa (shadow_of (ca_NF v) + Z.of_nat i))
        with (Z_to_bv 64 (shadow_of (ca_NF v) + Z.of_nat i)).
      unfold ia_hbuf_sh in Hi. cbn [length map] in Hi. rewrite KEEP by lia. reflexivity. }
    split; [exact (lmemA_itcall v C L DJF w M M' pb (pb =? S + 136) _ _ _ _ HM Hpb2 HA HG Hinv' Stk' ZS' Hrt' Cl' Ct' Cw'
                     C144' Cpb' Hput HNF)|].
    split; [constructor; assumption|].
    split; [exact Hok|]. split; [exact Lt'|]. split; [exact Lw'|].
    split; [split; [exact Bl | split; [| exact Bt']]|].
    { intros i Hi. specialize (Bw2 i Hi). change (2 ^ 16) with 65536. exact Bw2. }
    split; [exact HG|].
    split.
    { intros x Hx. apply HA. intros Hin.
      pose proof (fa_ofA_bounds (ca_sp v)) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
      unfold IA_SAVE in *.
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      { assert (DJ : disj_franges (fake_out L) FA (sp - FA)) by (apply DJF; right; left; split; lia).
        exact (DJ (bv_unsigned x) ltac:(lia) Hin). }
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - pose proof (stk_it_subA v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
        pose proof (ia_d_fC v C) as DFC.
        destruct H as [H|[H|[]]]; [unfold IA_CSTK in *; lia|].
        exact (no_shadow_inA FA (sp - FA) CS IA_CSTK (bv_unsigned x) Am_F Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) H).
      - unfold it_areasA in Hin. cbn [in_franges] in Hin.
        assert (HxS : S <= bv_unsigned x < S + 7176) by (destruct Gpb as [[-> _]|[-> _]]; lia).
        exact (proj1 (proj2 (ia_d_sS v C _ HxS)) ltac:(lia)). }
    split; swap 1 2.
    { (* r3 (KEEP): keepA's bytes outside the three state areas: fk_keep_out, or the fixed bytes through FFIX *)
      intros x HKx Hn.
      pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned x).
      destruct HKx as [HB|[HF|HMt]].
      - rewrite ELB in HB. apply FK; [lia | exact Hn | left; exact HB].
      - rewrite ELB in HF. apply FK; [lia | exact Hn | right; exact HF].
      - destruct (FFIX _ _ _ _ _ _ _ _ Hheap Hheap') as (FH & FF).
        unfold fk_metaA in HMt. rewrite EL in HMt.
        destruct HMt as [HH|(c0 & pos & Hc & Hpos & HE)].
        + exact (FH _ HH).
        + rewrite HE. exact (FF c0 pos Hc Hpos). }
    intros x Hfk Hcs Hcsh Hn.
    (* r2: a byte of the fake region outside ca_SCR v is the hbuf frame's flag-pointer word: fk_keep_out keeps it (NF in
       a fake block of LB), or the frame is apart from the fake region *)
    assert (OUTF : M' x = M x \/ ~ in_franges (fake_out L) (bv_unsigned x)).
    { destruct (ltac:(lia) : (ca_NF v + 56 <= bv_unsigned x < ca_NF v + 64)
                             \/ ~ (ca_NF v + 56 <= bv_unsigned x < ca_NF v + 64)) as [Hw|Hw].
      - destruct NFB as [NFK|[_ NFR]]; [left|right].
        + pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
          change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned x).
          apply FK; [lia| exact Hn|]. left.
          destruct (NFK (bv_unsigned x) ltac:(unfold IA_NFR; lia)) as (cls & A & n & Hin & Ha).
          exists (ABase.mkABlock (ABase.ABFake cls) A n). split; [exact Hin|]. cbn. lia.
        + intros Hin. exact (NFR (bv_unsigned x) ltac:(unfold IA_NFR; lia) Hin).
      - right. intros Hin. exact (Hfk (SCR _ Hin Hw)). }
    destruct OUTF as [E|OUTF]; [exact E|].
    apply HA. intros Hin.
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (OUTF Hin)|].
    apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
    - pose proof (stk_it_subA v C _ Hin) as H. unfold stk_out in H. cbn [in_franges] in H.
      destruct H as [H|[H|[]]]; [apply Hcs; lia | exact (Hcsh H)].
    - exact (Hn Hin).
  Qed.
End BrTA.

(** HP_mf for the record's memory part over MFRAMEA0 (an arm's own writes; the output between put0 and put1 inside
    [0, NO]): the heap through aheap_frame_a, given that every range MFRAMEA0 lets change is a client range of the heap
    (the whole-call composition's fact); the static tables' shadows because no such range holds one of their shadow
    bytes; the callees' stack's shadow stays writable because MFRAMEA0 only grows memory *)
Definition ia_mf_ivls (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 32, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 36); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK));
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 7176); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v + 112); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v)].

Section HPmfA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
  Variable CI : list (Z * Z).
  Hypothesis HFH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
  Variable LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Hypothesis HCL : Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst iv) (snd iv - fst iv))
                          (ia_mf_ivls v).
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  (* MFRAMEA0's ranges (the whole output) as an agree_out list *)
  Definition ia_mf_rngs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges :=
    [(FA, sp - FA); (NF + 32, 4); (CS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CS, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz CS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK)); (S, 7176); (ZP, 112);
     (P0, NO)].

  Lemma mf_agreeA : forall put0 put1 M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ia_mf_rngs M M'.
  Proof.
    intros put0 put1 M M' (_ & _ & E) H0 H1 x Hn. unfold ia_mf_rngs in Hn. cbn [in_franges] in Hn.
    apply E; intros H; apply Hn; lia.
  Qed.

  (* no range MFRAMEA0 lets change holds a shadow byte of the static tables [d_inflate_table__lbase, d_inflate_table__dext + 0x40) *)
  Lemma tab_sh_apartA : forall P n, AddrAU.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAU.d_inflate_table__dext + 0x40)) -> 0 < n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges ia_mf_rngs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n)).
  Proof using C rc.
    intros P n H1 H2 H3 x Hx Hin.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (ia_CShi v C) as Chi.
    assert (AmP : NO = 0 \/ amem_rng P0 NO).
    { destruct (Z.eq_dec NO 0) as [E|E]; [left; exact E | right; apply Am_P; pose proof (ia_P0 v C); lia]. }
    clear Am_P.
    (* b2, both image: the static tables' shadow range [SHB + lbase / 8, SHB + (dext + 0x40) / 8), named by symbol *)
    assert (Hx' : 2147450880 + (addr! (AddrAU.d_inflate_table__lbase / 8)) <= x < 2147450880 + (addr! ((AddrAU.d_inflate_table__dext + 0x40 + 7) / 8))).
    { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
      Z.to_euclidean_division_equations; lia. }
    unfold ia_mf_rngs in Hin. cbn [in_franges] in Hin.
    (*                (   , decscan r17 SHADOW-SUM): the 11-15 shadow end of the static tables was a decimal; named as Hx' *)
    assert (ShC : 2147450880 + (addr! ((AddrAU.d_inflate_table__dext + 0x40 + 7) / 8)) <= shadow_of CS).
    { rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. unfold HIGHMEM_LO in Chi.
      Z.to_euclidean_division_equations; lia. }
    unfold amem_rng, SHB, HIGHMEM_LO, IA_NFR in *. destruct Hin as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; lia.
  Qed.

  Lemma itb_mem_mfA : forall L RNG st put0 put1 M M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_mem AHEAPa L RNG st LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v) M'.
  Proof using C rc HFH HCL.
    intros L RNG st put0 put1 M M' [Hh T1 T2 T3 T4 Sw] MF H0 H1.
    pose proof (mf_agreeA put0 put1 M M' MF H0 H1) as HA. destruct MF as (_ & G & E).
    constructor.
    - apply (HFH L RNG st LB M M' (ia_mf_ivls v) Hh); [| | exact HCL].
      + intros x Hout. unfold ia_mf_ivls in Hout. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hout.
        destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _).
        apply E; [exact O1 | exact O2 | exact O3 | exact O4 | exact O5 | exact O6 | intros Hp; apply O7; lia].
      + intros x Hx. exact (wview_grows s6a_segs M M' x G Hx).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) HA
               (tab_sh_apartA AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) HA
               (tab_sh_apartA AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dbase 64 HA (tab_sh_apartA AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dext 64 HA (tab_sh_apartA AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - unfold stk_shw, shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *. destruct Sw as (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. intros i Hi. exact (wview_grows s6a_segs M M' _ G (A3 i Hi)).
  Qed.
End HPmfA.
End FXG.
