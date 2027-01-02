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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_ItBra () := KReplay.lz_vm "##~+C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A9InflCtx6a5ia_spI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3addK!sz+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!vZx7IA_SAVE!w_yca_sp!wD>t!wD=pow!x@82eq00I!w^?!x]=6modulo!xD@1!v$sMem!za%rdC9!t%Z2E16MemRel<disj_frangesC;!tyh6StackA7stk_out!xyx6ca_CSP!{&|CSTK!#3c{ZP!|,|!t%z4ia_S!t$yc!t${6i!y9}5ia_NF!x4|!t%z6IA_NFR!|Cy!w4$hi!#3Ji7LayoutA:HIGHMEM_LO!#8&<sub!xT|am!uHr8amem_rng!xQyfa_ofA!zX|I0!{[}I!t%}O!t%|P!v/}WN!t%}B!t%x9IA_LENFIX!t,x:IA_DIST!t-{8IA_ORDER!~QkShadowA7A_SHGOT!s}wVA!#7vsMem6a=!#3O$_bounds!#E@e:in!#E>&!#HW8or00!v@r9s!s-$_of!#I:<of_nat!tGr4nshz!u]85False!#K9-!#KS/x00C4!ty&5Lists4List2In!sW29Datatypes4prod00K!sFA!#KNx;ia_shz_rngs!w%<>pow_pos_nonneg!up84True!#N%=:pow!sf&!v>+9micromega9SatDivModCZ_mod!sP&!s,&K!#O^:1!vr<:comparison!tc>7!sL%e!wA=list02I!u$5:ZM!s1';!s|%!wY$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!wa=!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!vaA!vAG!sj=6option!}AF!t[$5!uME3!y$<8B!t^&!sH6!|u-CZ!sT$Checker_sou!y]?bool!#92>!sF$1!t@A=!t@0!sR6!|M&4find!#Q3{d_fC!x:F6C!#8\65proj1!sA83not!u'~sZ!t'~sS!t'~sI!t'~sP!t'~sW!xX88eq_ind_r!sD87f_equal!sC86!sa%!sB89False_!{bnD6A9!#E?$Sym@!#Fb%rng_apart!#@}8or01!#Y8<div!w6n;InflA_ItBra6nshz8A!#Az<div_mod!tj=mul!sC<=mod_pos!#Km$!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#5p?!#A%/3!#8rC!#Bd%!#;f>3Pol!#r>>1Z!t68!#5\27!#:NH!#=cE5!w;34Znat5Nat2Z9i!#Ij&!{`x=!#OD'_div!yxApos!#JVBdiv!#JV0!{xz=no_!u0&in!#`8x8ia_sh_Cx!#4[;sym!#5<8and_ind!#3K;2!sy9or_!#=sz!uC'N".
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
    ltac2:(KReplay.run1z (kr_t_InflA_ItBra ()) [] "#0n8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000p,1vp,1CO2g001KS10g001fS11g002BS12Q12g002_S13g003=S14Q!s%Cg003bS15Q15!s7$5Q!s2,!s%%5g004GS16O1O1S17O1S18O1S19O1!s$GS1:g004lS1;O2Q13!tR4!t#&<O1S1=O1S1>O1S1?O1S1@!uc$6IS1Ap,1vO1O2S1BQ!uq$7dS1CQ!s?'g008@S1D!t/'!s{&E!s6$5!s%1!sB&FO1S1GO1S1HO1S1IO1S1JO2S1KO2S1L!t4%8]S1Mg0097S1Ng009US1O!tD+!t+$!t}$PO2S1Qg00:5S1RO3S1SQ11!sO-DQ!t[6!tw,TO1S1UO1S1V!s7%WO2S1XO2S1YO2S1ZO2S1[O2Q10Q1BQ1[Q1NQ!t`$:Sp,1vf1f0O3S1\g00;ng00=>g00>TS1]!v?+@0S1^O2S1_f2f1O3S1`pB1000i201npB1120i211a!s1$1S1af!t;+0Q1LQ1ZQ!s:%!s1%0Q1SQ1Y!s:&SQ1Yg00AM!zg,!sI$CQ1Rg00BhS1b!x3,c!sB'2Q!s='!y24!wg$d!y\'eO1S1fO2S1gQ!wi%hQ1M!u}$O!sj1!y[$iO2S1jQ!wR%kO2S1l!t_&cQ1l!u&&!s1%0Q1hQ1k!s:&hQ1kg00DC!u>9E]S1m!u>,n!u>-m!u>7!|Y+e!{}3oO2S1p!uB&q!uB-!sn+!yk$r!u:&sO2S1t!t[&nQ1t!t~&!s1%0Q1qQ1s!s:&qQ1sg00G7!u:21!tv$:Q1^O2Q!y0'O2S1u!sE'!s:&Q!z9%v!td-]!td0w!td&xO2S1y!t,&uQ1y!tP&!s1%0Q1vQ1x!s:&vQ1xg00HS!td5:g00InS1z!ta,{!u$-z!{&+KIS1|O2S1}!tq&~!tq-!sM&Q1@O2S20!tq%21O2S22!t:&{Q22!t]&!s1%0Q1~Q21!s:&~Q21g00Le!tq/1g00NBg00O\S23!v$-^O2S24O2g00P9!uK0g00QTS25Q24!sM&6Q10Q25g00Rl!~u+O1S27Q23!#3-+27O2S28O2S29!sX%!uM-|O2S2:!s='!{Y+fO2S2;!s='!yT+oO2S2<!tE+THS2=!vf+UcS2>!w3+2?Q!{I-W>S2@!sB,A!sf%XYS2B!tt'!sE+!#3G$S2C!sg/Z4S2D!sg,E!sg%[OS2F!sg'D!sg3G!tw+\jS2H!#8w64Q1?O1S2IO1S2J!v\%K!s,%LO1S2MO2S2N!sn+^IS2OQ13Q2JO1S2PO2S2Q!sD+_iS2R!t4'!#74$<O1S2SO1S2T!s|%UO2S2V!sY+aGQ1iO2S2W!s6%b^!s6&XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2!xm$_O2S2`O2S2aO2S2bO2S2c!zR%26Q2c!z>%!s1&0Q29Q2b!s:&!s1%0Q2:Q2a!s:&!s1%0Q2;Q2`!s:&!s1%0Q2<Q2_!s:&!s1%0Q2?Q2^!s:&!s1%0Q2CQ2]!s:&!s1%0Q2GQ2\!s:&!s1%0Q2NQ2[!s:&!s1%0Q2QQ2!#8[%!s1&0Q2VQ2!#8[%!s1&0Q2WQ2X!s:&WQ2Xg00d5!{e-Q10!s%$1Q23!{n01;O2S2d!wg$HO1S2eO2!|'$!sR$7Q2dO2O2S2f!~],27!~W&g!~W&h!v~&fQ2h!tR&!s1%N!s%$\!s+$0Q11f3f0O2Q1Cf0Q12f3f2O!s$$g00eXS2iQ1_f!{0$jg00ffS2k!u''4f2!s_%2Q12!~K,lO2O2Q!sM'g00g@S2mQ24O1S2n!sZ1ng00hYS2og00i9S2p!sm,qO1S2rO2S2s!t]&jMS2tO2Q2tf!vW+4f3!sv%3Q!tG2Q1Rf!vQ&12f7f6O2S2uQ1:!sL'!sO,2!v]$3Q19O1S2vO2S2w!sb'2u!sF-!#:w-d!#:m,2xO2S2y!t$>!}~/G!s`/zO2S2{!t<A!s%+TO1S2|O1S2}!sj/~O2S30!ut2!u'7!s]031O2S32!tI72KO1S33O2S34O2!#:H+!v#8?!sz/5O2S36!uEG5!#@:$37!se,O1S38O2S39!zA%!uFB!sk$37O1S3:!si/;O2S3<!x/C!sZ1=O2S3>!ub-!}F0!uh2!tA$!um+S3@O2S3A!t?/!#I$'!u?6!#:Y%!sU/g!sI2m!sI5p!sI1!#:l&!u\2!s<&Q!#:},3B!s`2B!s`8!#:|4S3C!s`2F!s`8!#:u4S3D!s`&g00jjS3E!#3}%!s/+10g00kDS3Fg00k[S3G!s?%O2S3Hg00l;S3I!s9%f1f0O4g00l[S3J!t1&3S3K!td$CQ1Rf0O2S3L!s6$MQ1Nf9Q2mf1O1O3!s7&8Q2oQ2p!sq$2O1S3MO3!w^%i223lenpB012!s5$31P!s3$3!xx&!sf$7Q2m!#?q'O1S3N!t%+6Q1i!ss'!x]/tf5!#46+!{;$O!{,%f8f7O2S3P!#49%g00n<S3QQ1EQ1JO2S3R!uM%Q1EO2S3!#Ma$R!sB$!s?'K!#>y'3T!s/'U!sN'!s\$Vg00ndS3Wg00o@S3X!t,%f1O3pB0000i242Ha!ua$4S3YQ3VQ3W!si'!t-+pB1!sF$Zg00odS3[!#9_'3\!sS&!#:6&1R!s?&]!s?'gO2S3^!so+!tt$_Q!u`&WO2S3`Q!uU,W!uU,X!uU,a!s/'b!tp&!u@&W!u@,!u:'c!u:1X!u:3dQ3[!#GM13e!sT'!#HJ'Q!u6,!ym$f!u61g!sk$!#J,/3h!sk'!#Jr'!s7'!sE$i!s4'wO2S3j!sv1k!sv$!#FL'iO2S3l!sW'b!sv3!sE$m!s4'jO2S3n!sv1o!sv$!#M[/3p!sW'!#Ny'Q!tc,rO2S3q!sk1r!sk$A!sk0s!sW'A!sk6QO2S3t!sk1uf6g010US3vg010oS3wg011US3x!sZ$EO2O2S3yQ3SeS3zO1S3{Q3af:Q!s3%|Q3Tp-0!s%+!#3@&!s%3g0126S3}g012VS3~g013BS40g013nS41!sI%4WS42!s1%5@S43Q!s%7g015_S44!~B$45O1S4!#WH$47O1S48O1S49O1S4:O2S4;Q!t'$Q!s~$Q49O2S4<!s:18O2S4=!s4'7O2S4>O3O3O3g016>S4?O2g016jS4@Q3~O1O3S4Ag017JS4B!s8$g017jS4C!sh$!s+3g018HS4DQ1Nf!t:$Ef8g018fS4FQ1NO1O4f8Q!s20!sc%!s8%f8Q!sb%6O2S4GO4O4f1!t41!sE$5O2S4Hf3!sp-2!sp24!sQ&!uZ$IO4O4O4g019DS4J!sH$g019bS4Kg01:FS4L!s;';1S4Mg01;PS4NQ4Ng01<0S4Og01<PS4PQ!sQ&Q4MQ!sG$Q!sB$=4S4Q!sB;XS4R!v<%>CS4S!s1&fS4T!yI$FO2S4Ug01?IS4V!s9$!#=w,2L!xa%W!s,%XO2S4YO3S4Zg01?lS4[Q!sn&>O2S4\!u^$@SS4]O7g01A3S4^!tg7f:O6!sH%WS4_Q4!sE$K!sP7Q!ul9Q!s~:;O6S4`Q!v,9Q!v$$Q4\g01B9S4ag01B`S4b!s<$!u>%dO2!s1'GO2S4cO3S4dO4Q4]O7O7Q!t|p<O6S4e!t|BdQ4[Q!wa&!|z$f!t\M!t#@!x\4!s%H5!s%Q!yQ%!s$_S4gO2!uz$Z!uo&!umafQ!zt+2SO2S4h!s}&S4i!t$ab!t-'!|1$j!t6$U!t'+k!wtgRO2S4lQ4a!zc'TO2!t0+m!t0a!s}/!#j;%2S4n!t,+o!v<g!vB+!z<;5Q2|O1S4p!xr1qO2S4rO3!s_'@O2S4sO3S4t!x>,16O2S4u!u$+v!u$,!}79=O6S4wO8!s$3g01CC!sX,OO2S4xg01CeS4yf0f2Q3vg01DWS4zg01E7S4{O2S4|Q1MQ!s9%Wf0f2O2Q4{O3dg01FC!x/%f1O3S4}O4S4~i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__x8!s4$?i2@4__p!t>%@i2A4__p!t>%Ai2B4__p!t>%Bi2C4__p!t>%C!#@8F!#Ph'f3Q4XO2S50f7O2f8O2Q10f:Q1Cf8Q12f6f7!#Je%10f<Q1!#Wh%!sN$!#We$11Q4gQ23f6!sp$!#DP%:!sI%!#i_&!t2%1!s;%C!#KN&52Q5!sK+!sN%qO2!yt%53!sI%4fD!#CS-!s+P128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q2t!#E4$fF!uJ$fFfC!u>$fCQ12Q!#hY-!u^%5!v$&fCfEfF!#I_,!#H{'!#G<'!#H='!#FJ%f?fBf=f}p+01Dp+01Mp+01Vp+01_p+01lOEi2D7__arith!zW$Di2E7__sat14!s7$Ei2F!s7&1!s7$Fi2G6!s7$5!s6$Gi2H!s6%6!s6$Hi2I!s6%7!s6$Ii2J!s6%8!s6$Ji2K!s6%9!s6$Ki2L!t/&0!s7$L!t5'M!s=&2!s7$Mi2N!s7&3!s7$N!tn%Q2tei2O1H!zo$Of0O1!#]B/2w!yT'3PQ!#]b52{!sF-!#\\232!sC/!#[z-36!s@/!#Zw53<!sG/!#Yy-3A!s@-!#YIG!sU-!#YI:!sI-!#YI:!t]-!#Y2:!sI-!#Xs:!sI-!#X\&Q!#XW6Q!#Wp$!#Wf-:!#Wf29Q!#WX+!x,$!s-'!#WL/8Q!#W>,7!#W>9!x`19!ts%12f9!~X%6!xi:!sO&56!xi7!sC-!xi2!s@-!xi9!sG-!xi2!s@,!xiH!sU-!xi;!sI-!xi;!t]-!xi;!sI-!xi;!sI-!xiS;!xi3:!xiH9!xi/8!xi6!#jS$!xi/:!xi+:f9O2S57!xi:!sO&57!xi7!sC-!xi2!s@-!xi9!sG-!xi2!s@,!xi5S58g01F!xe$!#yh%2k!u?$!#86&!#]#'!#yM'!th%3RQ3UQ3YQ3ZQ3\Q3_Q3`Q3bQ3cQ3dQ3eQ3gQ3hQ3kQ3lQ3oQ3pQ3rQ3sQ3u!#=k?NQ3}Q3~Q40!#US0!#V\1:O1S59O1S5!s0$;O1S5<O1O2S5=!s_05<O2S5>!s:1!wh$?!s:'<Q!#VF&O3Q4?O2S5@!tT&!s/+!t]+!t,+!sz+5?Q4<!sd-!sa3!ssG!tf&;O2S5A!s:1:O2S5BQ4;!to0C!sz'!s/4!tx6!sx'5B!t%';!ui3!su6!#Y;'!s$9Q!#YI%!#X00!#Wg%9!s<1Ef9!#X<,!s2-!#Xq4!s+%If5!sK,S5D!#X|8!#YK,!x@$!t514Q!#Y{$O4Q!#Y+%!#K=9g01H?S5F!#KYUUQ4[Q4c!#Pe'!sS@u!#Q:/!#Ua\!t3@Z!#QS,TO2S5G!tkH5GQ4a!#Ms&ZQ4YO3!tv~!#X{&37O2S5HQ4[Q!tvV5H!#Nt&4Q2S!~[%IO3S5J!u1L!xc;!uHW!vZ%c!#Pn%2vO2S5KO3!uS$H!uSIJ!x'$!so2xO2S5L!wV/!u+:!uC~zO2S5M!uCf~O2S5N!uCF!u+f3!y$$O!u+e33O2S5P!{y0!tmf5O2S5Q!tmf8O2S5R!tm-!vw~!vw$;O2S5S!u0f=O2S5T!vwdS!s+$u!s|'@O2S5U!tmWu!va0!#5QyS!u&1rO3S5V!|/'eO2S5WO3S5X!#9RNc!ub$V!#7ZL!#c0D!#bMD!#aeD!#a$D!#_H,`!#_,4O8Q4xQ4~!#]v$!#]j$!#]a$pB012!#\U$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?i2P4__x!sR%!$#{$@!#E_A2k!$77$5O2Q11f0Q50!#H$,23f4!#X{%Y!#Kj$Cf9Q12Q5Y!#Y2%!sQ'f8!#HR$Cf:!$$@$9!#HI$Z!#Mn/2f8Q2vO2!#PT/:O2S5[!sC&x!#Im+!s]2z!s],!sT+~!#JC2!s=$31!sQ533!t|/!s:&5!sN68!#JW+!s}3;!sU6=!s}023f3!}Q$!sN,f!#Mm,!sL+!vw&qO2S5\!{v&]!sZ&f9Q5\!sT%1Q1!#N$%^!ss$!#P6%CQ1R!s=%_Q5_!s@$3!s6%`fC!#_l[!#_rZP!#_x$f0Q2tfDfFfGQ27!#_3P;f@fCf<fIp+01Ep+01Np+01Wp+01`p+01mOD!#_&$!#^V$!#^L$!#^B$!#^8$!#^-$!#]{-!#]p$!#]e4Q2H!#^K$Q!#]l0!xW&!#Us&!#P_,!#Us:!sI-!#Us:!#Qg,!#Us:!sI-!#Us:!sI-!#UsR<!#Us2;!#UsG:!#Us-9!#Us5S5a!vS6;!zs&2f;!~4%b!v\&S5c!v_6!sU&5b!v_=!sI,!v_<!sI-!v_;!sI-!v_S=!v_3<!v_H;!v_/:!v_4S5d!$E&-!v_+<!v_+<f;O2S5e!v_+fg01HcS5gg01I>S5h!u['4!#6w,!$2m'O2!$Ic$!sM,7!sM-!#Xq-1!sJ,!}j'!sP-}!sJ%O2g01IWp!#Y8%f:!#Xi^Q3{Q3aQ!$0}&Q!#:<=!#Xx4!#Wx/!#Y+$4O2S5iO3S5j!#U?0!s[,!#Uj,5i!#V`,k!#UW-S5l!#UF8!s+%Hf:!#T]-m!#TQ7!{\$n!sP1of4!s5/p!#Uf95Ef6!sN/q!sl1rf3!#V7+:Q4EO4S5sO4O4S5t!#USA!#CI^h!#Q6&=O2S5uO3S5v!#T,+1!$e%%2S5w!#EZHw!#R:,vQ5u!#G>,S5x!#Ebv!#T&%!tnO!#Sd,S5y!#GGwu!#I//S5z!#JyM!#I{&1fO2O3S5{!#G9L!#IBbn!#IB%|Q!#I7$}!#I71eO7S5~!$%:`!$,R,1UO2S60!vD'61!$&<ff!z5$!t3$!$-T'62!t$a!$+E-7!$,D+63!s}g!$'2'64!sua!$+4$!$-''65!su,!{&]!|g'S66!|jH!zl,!#Lv2S67!#L{l!#Ls$i2R5__x1!$I&$R!#M&G1!$&V,5f4O2S68f1!#;Z$1Q12Q68f4!#=_%69!sR%f9!$\U+5[!sA%:!sA&2f:O2S6;!#=q%:f;O2S6<Q12f2!}z%!#J:25!#J:$6=!#J:$6>f:O2f=O2S6?!sl$:!sy%@!sy%!#JE%!s:%AQ5_!#JB%7O2S6BQ!#J?$!sC$C!t|+!s5$D!#No'9!tW+!#JSRS6E!#J\cR!#Jb'1!$bM$!$XY,!v$%FO2S6GfIfJ!#J|9^!#K#,!#Jv&G!#B8+CfFf=fLp+01Hp+01Qp+01Zp+01cp+020!#K#/E!#Ja,!#K3YO4!#AYj!zS,!#@:%!#@32DQ1Nf!z/$Hf1!s5&3!#41$!#>T{uQ5wO3S6I!#3W1J!sdBn!#><+6I!sj$!#:Y5!te9!t&J!#]t,!#3QMS6K!~[60f1O2S6L!$gh/6Lf1!}i2f1f2O2!$g>'!sF%!{{;S6Mf0fG!zp$!z|&fCO4!z=s!uN$!#R<2m!#K-05e!#N8<!sI,!#N8;!sI-!#N8:!sI-!#N8R>!#N82=!#N8G<!#N8-;!#N846N!v-6=!#N6'=f<O2S6O!v7&S6P!v:6!sU&6O!v:=!sI-!v:;!sI-!v:S?!v:3>!v:H=!v:/<!v:2S6Q!#QJ/!v:'>!v:+>!#9x$R!v:+SQ5g!#Pq,4!x]%Cf<!#Q@A!sM,!#Q@B!sP,!#Q@-K4p!#Q@&<!#Q@~!#Q@0!#P,9!#Op,5o!#Nr-!#ON35q!#Op-f3Q!#N~%6T!#7PB!#M/D!#Kl[!#K?XoO2O3S6U!#K?K!#J2D!#IRD!#HrD!#GFE!#l>C!#G;D!#FfH!v;-!#Ff4V!#Ffr!s+$!#F]K69Q!#Et$!#Ek$!#Eb'o!~i%Q6?Q6@Q6A!#Dv%6O2S6W!s3&:O2S6XQ!#Dy$!#Dp0!se&!#DpTY!#Dpm6GfKfL!#DT<!#hL3I!#5B+EfHf=fNp+01Jp+01Sp+01\p+01ep+022!#DT~!#DTa6KQ6Mf0fI!#??/E!#??~!#??+!#;`'!#8{%6R!#;`<!sI-!#;`:!sI-!#;`R@!#;`2?!#;`G>!#;`-=!#;`3Z!ua6?!#;^'?f>O2S6[!uj&S6\!um6!sU&6[!um=!sI-!umSA!um3@!umH?!um/>!um0S6]!%-u/!um'@!um+@f?O2S6^!um+_!#>M2!x6$Cf>!#>MA!sM,!#>MB!sP,!#>M-LQp!#>M&>!#>M~!#>M0!s%%!#gZ@Gf4!#Nd/<O2f<!#fT,6`O4f2Q5D!#g::n!sU1af<Q5EO4!#g2+!t'-;O2S6b!$q4/!sc-!#?P$c!#Oz|60!$<A&|O2S6dO3S6e!#ePS!#P&%eQ6d!$<L~1!$;l$!tkX5G!u_'}O2S6fO3S6g!ty+S6h!t|w!#_R%!$>?H6g!#C:0nO3S6i!vl~!#gK1!#WZ$<O2S6jQ4rO3Q5W!$3p3!$gR8>O6S6kO!$n<l3?O2S6l!tE+!s}_!#ge&6d!uD%!#hg'!s}alQ4aQ5!#fc+!#EyD!#g|at!u3$j!u34!#Fm_i!#Fm=n!#Fmxi2S5__x1!$jZ$Si2T!s5$!#;/$T!s+$@S6o!#7rJ!#:/%3!%BY%6p!#fs0pf6!#;a$!sO%f;!#[]-f;!#V7$q!sG-2!#}f/=O2S6rQ12f2!#gd&!t@+!$jv%qO2Q2eO!s^$!#?F':!sl,Q1:f;!sE%!#H[%;O2S6sQ6sQ!#fc$;!s{%!#He-f;O!#HdYt!#HdiS!s+$T!#Hp$S6u!#Hs$MfN!#fIE!#H|2!%>f'fK!#?z+GfJf=fPp+01Lp+01Up+01^p+01gp+024OF!#G'r!#I,sK!#I,/G!#I,~!#I,,B!#C[06^!#Es<!sI-!#EsRB!#Es2A!#EsG@!#Es-?!#Es1v!u<6A!||+Af@O2S6w!uE&S6x!uH6!sU&6w!uHUC!uH3B!uHHA!uH/@!uH-S6y!#H;/!uH'B!uH+BfAO2S6z!uH+{!#H;2!wg$Cf@!#H;A!sM,!#H;B!sP,!#H;-Mnp!#H;&@!{lmoQ!~u'OfP!~uX!%I{%fM!v\,IfLf=fR!$>N5ip+026!~u~!~ukM!~u0I!~u~!~u/F!z=16z!|0UD!|03C!|0HB!|0/A!|00|!to6C!|-+CfBO2S6}!tx&S6~!t{NE!t{3D!t{HC!t{/B!t{+S70!~'0!t{'D!t{+DfCO2S71!t{'72!~'3!w@$CfB!~'B!sM,!~'C!sP,!~'/OK!~'+B!~'wQfR!~'X!%TF%fO!v\,KfNf=fTp+01Pp+01Yp+01bp+01kp+028!~'~!~'kO!~'0K!~'~!~'$!{cJF!{c3E!{cHD!{c/C!{c-3!tJNG!tJ3F!tJ>S74!}i/!tM-D!tM&S75!}0%!tMJH!tM3G!tM@6!s~KI!s~3H!s~<S77!#33%!s{CK!s{3J!s{6S78!sm1FQ3HQ!%]/'2f0O4Q!%]&,79!t53LQ2mf2!t5-K!%\x%2!%\x%7:!tC1!u5+!t=54!t=4;!t=3NQ2mf4!t=-M!t=&4!t='<!t='!t/65f1!t/2=!t%$C!%=Y$2S7>!t9,OQ2mf5!t9-N!t9&5f1!t9%?!t9%!yZ&!t917f3!t92@!t9,4O2S7A!t9,RQ2mf8!t9-Q!t9&!$8G$1S7B!t9&!si+5O2S7C!si,SQ2mf9!si-R!si&9f5!si%DO3!tz'6B!s_,VQ2mf<!s_-U!s_&<f8!s_%EO!~$0WQ2mf=!sW-V!sW&=f9!sW%FO3!xT&!sF$YQ2mf?O1O3g01PhS7GQ1!x6$@O1!xw&11f0fX!#9j$XQ12f0fZ!x4'!sj$[!t2&Bf>!t2%H!t2$!#Q$$i2U2HxpB112U!y{$!%t#$1!t2&f!%__$fWQ12!s9'Y!t+0Z!t+&Af=!t+%IO3Q!tu%7H!tq+Q2mfCO1fZ!su%Z!su&CO1f0O2S7J!x{&!tW-!#=k'mfB!tD%Q1CfY!s`&BO1Q7HO2S7KO!#M\&M!y\/!%~D/4S7L!yv,Cf?O4S7MO3!s]7!#;r'oO4S7NQ!sN:!%jl44S7O!sT<!%j`34S7P!sT<!%jT34S7Q!sT<HQ2MO4S7R!sH<OQ2PO4S7S!sH<RQ2UO4S7T!sH&t!xS%!s$'Q25fDf@O2f;!sa&!vo/Df@O4S7UO3S7Vg01QFS7WQ3!xm$3HQ!%l-&Q1Nf0f0i2V1pi2W1zn200112V00012012W12Wi2X1e!xo$XS7X!t50EfAO4S7Yf0O6!z<%Q1ffAO3Q!t<=1!t27!t,'Z!t,0FfBO4S7[f1!t,,!$?z&F!}h'!s9,G!}J$QcS7\!s>/!s2$!zw'0O1f`!zw%`!zw&0O1!|@&0fE!#DL$!|\,Q1f!t9$25f2fGO!$:7-!{{%3!t&+!t?+O1S7]f_!t4%_Q12Q7]!t0%!tz,D!t77EO3Q!u2&f!vZ$!#8z$1Q7]fc!su%c!su91!su-!&0>,f2!u$$12Ui2Y2HL!s2$Y!#:Y%!%l+%f!#5e%!t4$b!t4%b!t48!$Fd$!t5&!#Pg$B0!u~'YfFf0f>f1O!#cV$O!sB%fHf0f5O!#cp$Of0O!%H<$!s0-i2Z4Hin!#c\$Z!#NK'!{9%NQ7U!|,/7O!s73P!s73Q!s73R!s73S!s73T!s7&!|q2S7^!tY1YO3S7_!t\1Y!t\3Y!t\3Y!t\3Y!t\3Y!t\3Y!t\4S7`Q25!{x$2!#:&$!tb&[O3S7a!|~,7XQ7N!|Q,GfCO4S7b!}X/ofC!}X/7Z!sX0HfDO4S7c!}'/!$+Q&H!}',!s9'I!zr,m!|~:!yk/!|~2G!{m5o!t4$!|~$I!|~Bm!|~,dfa!t4%a!zy$d!zy'!tu'F!t77G!u2,o!|~1dfe!su%e!su9!|~3m!|~3!|x7o!|x,dfd!t-%d!t-8!$2l$!|x-L!|x0Hf0f@!|x4Jf0f7!|x?!|p8O!yY$!{%1[!{%3[!{%3[!{%3[!{%3[!{%6e!tF1bO3S7f!tI1b!tI3b!tI3b!tI3b!tI3b!tI2S7gQ25!{?$!|J-OQ7cO3S7h!|J1O!{p,IfEO4S7i!|J-!#kG'E!|P3!s^-JfFO4S7j!|P-!#kt'J!|P+!s9+K!zD+!#@P'!|P3!yC/!|P2I!{?4!tr+J!|V'K!|VA!tE'O1S7k!#9_0k!zW&!t{+H!t==!~h,!s9'!|b1kfg!t%%g!t%9!|b2!s>+!|b?!&/_+!t4,f!t4%f!t48!sX-!|n/J!|n0Jf0fB!|n4Lf0f9!|nTP!y}$!{:1c!{:3c!{:3c!{:3c!{:4l!t31iO3S7m!t61i!t63i!t63i!t63i!t60S7nQ25!{7$!|H-PQ7jO3S7o!|H1P!{h,KfGO4S7p!|H/!#hr&G!|H3!s^-LfHO4S7q!|H/!#iG&L!|H,!s9'M!z0,B!|H:!x{/!|H2K!{15@!t:-!|H$M!|HBB!|H,r!#9%0r!z7'!t{'J!t==!~`-@!|H7rfi!t%%i!t%9!|H3B!|H@2A!s~,h!s~%h!s~8!&8k,!|:/Hf1O1!|>0Lf0fD!|>4Nf0f;!|>TQ!ys$!zu1j!zu3j!zu3j!zu2s!sx1pO3S7t!s{1p!s{3p!s{3p!s{-S7uQ25!z_$!{p-QQ7qO3S7v!{p1Q!{8,MfIO4S7w!{p/!#f_&I!{p3!s^-NfJO4S7x!{p/!#g4&!#a2'!s9,O!yX,F!{p:!xY/!{p2M!zY5D!t:-!{p$O!{pBF!{p,y!#870y!ym'!t{'L!t==!~0-D!{p7yfk!t%%k!t%9!{p3F!{pAE!s~,j!s~%j!s~8!&@{,!{p/F!{p4Nf0fF!{p4Pf0f=!{pTR!ys$!zb1q!zb3q!zb0z!se1wO3S7{!sh1w!sh3w!sh+S7|Q25!z9$!{J-RQ7xO3S7}!{J1R!zj,OfKO4S7~!{J/M!#5'$!{D/!sX-PfLO4S80!{D/HfP!{>,HfQ!xx,H!{24!ws/!{22O!ys5M!t$$!{+$Q!{+BHO1!#6j/!s:&!x}'HfN!t,7!}4-M!zn0!sy'm!sy%m!sy8!zr3H!#A$@MO2!t+2l!t+%l!t+7!sV$!zr/D!zn0Pf0fH!zn4Rf0f?!znTS!y?$!ys1x!ys,8!sR2~O3S82!sU1~!sU&S8!wv$PfL!zH/SQ80O3S84!zH1S!yn,QfMO4S85!zH/P!#3[$!zH/!sX-RfNO4S86!zH/OfR!zH,OfS!xL,O!zH4!wB1!zH0Q!yA5P!t$$!zH$S!zHBOO1!#5B/!s:&!xG'OfP!t,7!|D-P!zH4OO1fo!sy%o!sy8!zH3O!zHAP!zH0OO1fn!t+%n!t+7!sV$!zH/B!zH0Rf0fJ!zH4Tf0fA!zHTT!y?$!y`&7!s?15O3S88Q2tQ25!xl$!yw-TQ86O3S89!yw1T!yE,SfOO4S8:!yw/U!~^%!yw/!sX-TfPO4S8;!yw/RfT!yw,RfU!w{,R!yw4!vq1!yw0S!xp5U!t$$!yw$U!ywBR!#4F5R!wv,RfR!t,7!{s-U!yw4RO1fq!sy%q!sy8!yw3R!ywAU!yw0RO1fp!t+%p!t+7!sV$!yw/@!yw0Tf0fL!yw4Vf0fC!ywKtg01R?S8<Q25!xy$2f0O2!sH,n20010!s#$2110!s3&!sF?1!sF31!sF~!sFzQ25fCf!&LI$R^S8=!&fS$fDf@p+01Rf0f8f[f1g01TDS8>!xA'4f[!x<%[!&fJ'tfWO3Q2iQ3}Q!#os/4Q1^O4Q4@Q3HO1O3S8?f[O2eO:i2[3AmP!ws$[!xC&[f0f1!xC'!s:&Zf0fV!xW+1f0O2!wU-12!s/&!sZ-Y!sLHZ!sLH2!sL%i2\1x!sQ112\!sQ13!sw7!sL/!zJ$1!#z-&F!$+:-E!$+:&8@!sH,G!sH$S8A!sX+1iO3S8B!#zu-I!sK&C!#xx%3N!#48'f0fH!wo%H!#zk$J!~s/fK!su$!#z]'!#3t,!#zW&3NfG!sg%GQ12Q3NfI!sh0J!sh%!tG%1i!#5Y+3NfJO2S8DQ1CfJ!sb&0O2S8E!yF&!t<-0!s[,I!t<%I!sX%Q1iO2S8F!sY$!t3$g01T^S8GQ13Q2IO1S8H!sK&!z/%!td$0!td$!t%$WQ3v!tj%O2!#3u%!$7<'8HO2O1g01U;!s;/g01VYS8J!&_#'8KQ5!''K'@!&ql$8LO1S8M!#6\&7Q12g01W:S8!sJ$8G!sd,OO2Q2gO2O3!$Po%8Pg01WWS8Q!sK,!&b$'!s4$SQ10Q3^Q1CQ2g!s:$!#8`&S8Tg01X>S8U!sc,V!sc$!th$2S8W!vl$!s7$2gO2!}g$g!sB$!sk,Xg01XeS8Y!sk,ZQ8L!uE&8O!u[$!sS'[g01YKS8\!sS,]!sS,2gQ27!sS,^!sd$!s=$1NQ8J!&`V18_Q!vT+!s@,2Q!vU+!sU2`O2Q20!v[/aQ8Q!sL3bQ!vQ&f!vQ$0!vQ2cQ8U!sY3dQ!vG00!vG&0!vG2eQ8Y!sa3f!vH-`!vH0gQ8\!sT3h!vI-0!sC+!sZ,i!sk$!sC%!vO%!$>k'PO2S8j!z;-P!z;&kO1S8l!s<']!ve1P!ve$!sk1mO2Q1w!ve/n!ve$!sL1o!zC'!s4$p!vp$j!s:$w!s:$!v5,q!vp$!sd1r!sP$P!zD&s!v{'P!tG$Q11!sl$!v{0t!v{$!sl1uQ8k!v{'m!v{0v!v{$!sT1w!sT,1w!$Dc+!sZ+x!sk$!sC%!v{%m!sf0yQ!ve,m!ve7!sU1zO2Q1r!ve/{!ve$!sL1|Q!vZ&q!uw$r!vZ2}!vZ$!sY1~Q!vO0r!vO&r!vO190!vO$!sa091!vO-z!vO/92!vO$!sT13!vO-r!#w,+!sZ+4!sk$!sC%!vO%!$#$'iO2S95!zL-i!zL%96O1S97!s<'b!ve1i!ve$!sk18O2Q1j!ve-99!ve$!sL1:!zL'!s4$!$<0$n!s:$j!s:$!v5,<!vp$!sd1=!sP$!tq$2S9>!v{'i!tG$!v{$j!v{2?!v{$!sl1@Q9!#Iq&98!v{0A!v{$!sT1B!sT,1j!$,&+!sZ+C!sk$!sC%!v{%A!wc0D!zL-A!zL7!sU1EO2Q1Q!ve/F!ve$!sL1G!zL't!uw$Q!zL19H!vZ$!sY1I!zL1Q!vO&Q!vO2J!vO$!sa1K!yv,9E!vO0L!vO$!sT1M!zL-!u/,!sZ,!sk%!sC%Nf5Q3vQ3wQ!&nU%!u=$Q8peS9OO1S9P!#?+%!&y]%9QQ!'/P$!sN$S9Rf=!sf1!yY$Q9;eS9SO1S9T!vD$OQ!&U2$!sD$S9UfEQ!t,%V!t,,!$[h+!t&&WfM!sL&X!sL,!#BX+!sL&YfU!tP1@!u8%SeS9ZO1S9[!sc,P!sc%P!sK&S9\f]Q!sL%]!sL,!$?P+!sL&^!$N{0!$Nu+f1!&qc$9_Q3af4!s3&`!%M>%!%M83DQ1Nf1O2S9a!$|$C!$t@Eu!$q%3!$rwB!s[-S9b!$pUB!y:$1Q1:!'57$1!$G,&9c!y`%pB1128f!#<m+p+02BO!&T5$Di2]!&T5$2!&Tn$]i2^!s7&!&UG$^i2_!s7&!tE%_!s='`!s=&!&U_$`!se%!s+$Qi2a2H!tz%ai2b3H!&Uc%bi2c3H1!s@%ci2d3H2!s@%di2e3H!uV&ei2f2r!$S1$fi2g2q!s2%gi2h3H!t?&hi2i3H!tt&ii2j3H!tp&j!sk'k3H2!s`%ki2l2r!&Vh$li2m2q!s2%mi2n3H2!s3%ni2o3H2!v8%oi2p3H2!#SU$p!tr'q3H1!vG%qi2r2r!sR%ri2s2q!s2%si2t3H1!tr%ti2u3H1!tr%ui2v3H1!tr%v!s+$ci2w3H!&Z:%wi2x2r!t?%xi2y2q!s2%yi2z3H!&Xu%zi2{3H!&Y;%{i2|3H!&Zh%|!s+$bi2}2H!tq%}i2~2r!v~%~i302q!s2$30i312H!tp$31i322H!to$32i332H!tn$3!t<%ai342H!tm$34i351r!s1$5i361q!s1$6i372H!sT$37i382H!ti$38i392H!th$3!t\%Q!s+$O!#G=0iO2Q!#<,+!#G:1i!#G:0iO2S9dO2!'I~0!s<$e!#8W+!#GH0!t-$;!#3;'Q9!#{3$Q9e!#<5/!#GJ0!s[$!#;|,!s[%1!s[$!#8S,!#GD0!s[$!#;v'd!#8M,!#G>0!sN1e!#G;3!sb$!s@%NQ8KQ8PQ8RQ8TQ8VQ8XQ8ZQ8[Q8]Q!#K32_Q8aQ8bQ8cQ8dQ8eQ8fQ8gQ8hQ!#H42jQ8nQ8oQ8qQ8rQ8tQ8uQ8vQ8wQ!#Da2yQ8{Q8|Q8}Q8~Q90Q91Q92Q93Q!#Ab195Q99Q9:Q9<Q9=Q9?Q9@Q9AQ9BQ!#>719DQ9FQ9GQ9HQ9IQ9JQ9KQ9LQ9MQ!#;80Q9PQ9RQ9TQ9UQ9VQ9WQ9XQ9YQ9[Q9\Q9]Q9^feQ!#:]$f!#8e+!$Fd+!#:d%g!#8e:!t9$!s%-3}Q3~g01Z1S9h!%xK$g01Z]S9i!s1%[F!s-&g!%to&9jQ4>O3!&Pg/46O2S9k!s:15O2S9lQ!sp$Q9j!&T',4!so%mO3S9n!&Oh%!tM'Q4!&Py&!s_+9k!t=+9lQ9m!&PB&!%zU&9mQ5i!%zJ&9oO2O2!%zN+!%9m2!%86$f!&Py85!%8w/4O2!&P:-O4!sF+6H!sQ,H!&Pm-!&P2G!s=:g01\ES9p!#<dUsg01\iS9qQ4!%1x&O6!#<kH60Q9q!%1i$g01]PS9!{D$4s!%4M&VO2S9sO3Q6l!%9`+8!%5rY9b!%7eDa!%SC&iO2S9t!%9$+9u!tDD!s=9!vrW9tQ!vm1S9v!vpTQ!vk%9t!vk&4pO2S9wO3Q4uO3S9x!vnM!t@@l!tz0!#BTIu!s[0S9y!%46&!%41XQ!#3a18L!#bG'!#8H$!%g=$8NQ1@f5!%g,$!#8O'10Q9cQ!%3I$!#Hv%6!se+S9z!sh&4!#;m'f6!sh3!sG$5Q1!#x_'f4!#:/,!s+8!%1e=f0fYfgfX!#:J'fff^f5flp+02CO!#=u$Di3:!#D?$3!#>n$:i3;!s7&!vX$3;i3<!s7&!#?J$<i3=!s7&!#?g$=!#>g,a!s+$b!s+$c!s+$d!s+$ei3>3H3!#@X$>i3?2r!t,%?i3@2q!s2%@i3A3H!#@S$3Ai3B3H3!#?~$Bi3C3H3!#@#$C!sk'D3H!#F~$3!$qP$!&~6$g!s+$!&vH$i!s+$!#E0%!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!#D`%!s+$q!s+$r!s+$s!s+$!&~u$u!s+$!#D8%!s+$w!s+$x!s+$y!s+$z!s+${!s+$!#Ch%!s+$}!s+$!zW$!v&&!uI%!u\%!#CD%!s2$!wT%!v6%!w>%!w3%!#D-$!#Bz1!#?V~!#?V~!#?V~!#?V+!#?0;9_Q3aQ!#Pa$!#P^3!#;V$!#;N+!%C^D!#8B$8HO2S9!&%0&S9|!#4::!#[r%!sV%}f!#Ig$!{/%!#NN$^!s+$_!s2-!#Nl/pB!|~?!s+$!{w~!{w~!{wfJQ!#ps%!#Km+8H!#Kg,I!#KV$!#q@&9~!#KP0!sc+!#KJ-~!#KJ%~!#KJ3!sU+!#KD-~!#KD%~!#KD3!sU+!#Jn&8I!#K>1!sH49~Q8H!sH,I!s:&!#K2~!#K2~!#K2~!#K20Q9fQ!#JjC!&D2$!#I5'9n!#H[$!s7,kQ9lO3Q!#Hg_2!#HG+2!#H`/!s40!#HFB!#Do\!#D%I9{Q9qQ!#C]6!#B<$!#B8F!vu&10Q!#cX'!#AH%z!}C5f3O2f2!#A=32!#A06!#@|'f0fgfff5fl!%0i-3:!s+$;!s+$<!s+$!#@&G!sP$>!s+$?!s+$@!s+$A!s+$B!s+$C!sJ-!#?S~!#?S~!#?SgO6!$8h+!$$&01|O2S:0O1S:1Q1iO3S:2eQ:2Q!$0r&!sQ/p+01Bfyg01^3S:3Q:0O1!#6g%:1!'&-`f6Q3yO1!'ZM%!s0$!#=uD!#==%!'Dz$4|Q4}!yo&!#=I0!#=>1!%7qei3E4cst!#`0$EfK!$,o8LO2S:4Q1CfLQ!$,e$!$+Y$f1Q:1f0O6Q!$4X-K!#YC$K!$4X,G!$4X$8?fK!$47$3F2E!tQ$3F!sq$UfK!$465Jf0fF!$46J!$9'AQ!$7[A!sF~!sFO1!sfVi3G3HinpB013Gf!$Ce&!wU%n!'xS,s!wU&O!%S}-nf4!sG%4!sG,!%E+/n!&k9$Cf5!sG':3Q2qO1S:5!|B&2rO2S:6!%@Vk!#G4fY!#Tz'!#F~?4XO2!|csp!|[$!#|{&^O2S:7eQ:7!w<,!&$l$Q!&ek%!'|e'58Q5a!|@%8!sP,;O2S:8Q!&b_%!sS%!$E,%n!}]+f0!&^K,2f0!wZ$!}`-3Q12Q8GQ24!+>q06O1!$D5$!'[ArI!'T_-!s$KS:9O2S::g01^XQ24O1O6!v#&::!&r6/::!uX+g01`;!uO$i!zY$pQ!'L_%S:;O1S:<!zd'oQ:;O1O2S:=!ziGg01`\S:>Q55!#Hv$:!&LA$RQ55O2Q!'n''8G!sH'!#H5&!#Yl%:@!#8s;7!#yF$:AQ3af;!s3&B!#yS9!#yIbj!#yI\!&{^'Y!#cA/!#yQE51!#yQ+Q23f!'QB$!v@-!#yV%]!#yV'1S!#yV'3H!'Ne%!#>S$H!|r-!}J_!s\$3E!tc'4O2S:CeQ:<Q!y$IQ:?Q!xC=Q!x<$Q!x5%!#4qe!#f8'!#4q;9;!#4i-!vEt9;eO4!{K,!|p$O2S:DO2S:EQ:5Q!#8BI:>!sc'Q:CQ3mQ:E!|7/!voG!'\3H!s%$4A!&%`=5D!&A0-f:Q5r!'@E:E!sP0!'@B05p!#ne\!}/M5uQ4U!}/+!%xJc[!yi/!~cM!%~J'!#N?$!#nuW!t5A!&$|'VQ1NQ:9O2!%}[%I!t}+e!&#4\w!tLA5I!&&P+4\Q5HO3S:F!ui'!tD[6k!tDA:F!xU$!'qsjfQ4[Q6!'tG&S:G!sua!&#f&4!'6v&!$2y':H!t$D!'3Oq!&'E8?O6!%~6,:I!#q1`!s+$!&F'BB012A!s+$!$ed$C!#4BM!#;M'4!'05$Q3mQ:8!#5[/!#Cv%2f:!{h$f9O2!%|T%f=Q5Z!s0%?Q1!'1J$!#D5$!'0=$!%}F$8!'1C%!'i;$54fF!#We1!s+M!&FZa!s+$!'i&;MO2Q11fMf!+6s$!$WR$12Q:D!un$!#C]%Q:DfJfLfM!#Te,!%fRGf7f@fIfAp+01Kp+01Tp+01]p+01fp+023O!#;a$!#;yw!s8$Q!s2$G!y:$O!#NM&!#N/+w!''l,!'\D8!'+4,!'\D4!sC-!'\D1!s@-!'\D8!sG-!'\D1!'-_,!%lN-!si+5cQ5d!ty5w!&^u,!uA9!&_=,!uA5!sC-!uA2!s@-!uA9!sG-!uA2!&ah,!uA9fQ6NO!'a'5!&]|+!uA9!&^D,!uA5!sC-!uA2!s@-!uA9!sG-!uA2!s@,!uA5fmQ29g01aMS:JQ27Q28!$gq%<f0frf5!#B}M!#B]:!#5%@!'-92!']-'?!'-9/:K!'-c>!$3x'5iO3S:L!s^-M!s^&!sg+!s8+!tB8!sb-!'^4&k!s_3!sq5!s88!'^jW!#k4/:!#ED&n!&Fd-!'^+-I!&_g?!&H^$!#ER-!#FA-!#Eo0!$5S1!#P9`!#Y2$h!#EHI!&DpD!'QmtuQ!'Y~'!&E:W!'Ys~!'Ys=uQ!'Yh'!u,Y!'Y]~!t0%O!tn`!'YGjuQ!'Y<'!tWY!'Y1~!'Y1%uQ!'X~'!trY!'XsjnQ!'Xh'!tWPn!v@0O!&Qmx!'60$u!tfH!&PD%|!v4-!#L}c!$Au%8!'4S'!#M&ih!w8%!#N+'!#TFca!+=n,:N!#Mvd!&m/j!zn+!';Y+uO3!|m/!&MV1!#N=xQ!#?n@7CQ6:!#B0+12f2!'Yq$!#k$%!&mJ&!'Yh:2!'Yh$!sT3!'Yh62!'Yh$!sQ2!'Yh42!'Yh$!sN3!'Yh:2!'Yh$!sU3!'Yh34!'Yh$!sN+!&N\&!sL-6>!#rN$1f3Q6!sg$!t2$:!#IX&!#P9$:!#Pi%6XQ!&p/823f;f!#F,'!#PV~!#PV8f0fJfK!#OaSHQ27fAfGf=fMp+01Ip+01Rp+01[p+01dp+021OCp!#Of'!#r@`f6O:i3I5Am_F'!s9$I!#O[0!xP&!%s#&!#IF,!'Ya'6PQ6Q!y$2!sV'!&mt+!sV-SQ6ZO!+q_/!sV+!&k]+!sV&:!$sT-f!#J>%=fgfsf6!#J>e!'#{Z!'O,D!&\H,!'A`t!#3\$!s+$!&yxE7AQ!'>6o!&VOK!{;'K!xO,DfJf>!&V=>D!{A-!#zgkf7O:!{>8m!z65!'6c'6\Q6]!{>2!sV'!&TP+!sV-_Q6v!{>2!sV'!&R^+!sV&:!%#=-o!{>&?fefuf8!{>~!{>C!'/ED!{>/V!{>~!{>J!'$\q!&Rp?!#7S3M!xO,FfLf>!&R^>!{>y9!{>9!%os'!&Yn,!&~b'6xQ6y!{>1!sV+!&Q<,!sV,{Q6|!{>1!sV+!&O{%6}!sV':J!%pJ4!{D&Afcfwf:!{D~!{D8!s%%!{J/c!#V_e!#Ga4!&k?z!s+$S!s+$!&k,&:O!umK6WQ!&h%y:P!&Q,`!%xU&O!%x{,fNf>!&Q,~!&Q,1p!|R%;!|R:B!{J5!&f/'6~Q7!#dq1!sV+!&Vz%71!sV-72Q73!|R2!sV'E!#FV&fEfDO2S:Q!s_':J!%pk4!|[&Cfa!|W~!|W>!#d8:!'l[+;Q5j!#bE&?!$Nl>!s+/Hf3Q!''$%!s8%6a!#av-!'B~6!'&O,f<!sC06bf7!sC1E!#b8H!&x]D!#VEWIQ4[Q6f!#X,Hf!'%4,IQ5GO3S:R!#VSL!tnW!'k;$I!tnH:R!#[N+5H!#SU$!tk~!'${/5w!'$p0!'iB+!'$UF!'F3g!'gJf!&~L5!srWtQ!'/z0!#9~&4!#Wz~!#Wz+!#:66S!#3LJ!&To%1f:!'PE+6<O2O2!s>+;O2S:TQ11Q6qQ12f:f!#U~05]f:O2S:Uf?O2S:V!'G+%!+06$5`Q5_!#UK~!#UK8!#;n6W!#;n&SfT!#7u,!&q,]JfPf>fV!#Up41mp+02:!#;nxO1fyf<!#9kpQ:OQ!#?/&!v=$!v4^Q!&/b,!v?~!v?=f=!#?/9!&#<&!#>#%:Q!&rA,74Q75!#?/1!sV'F!#>W'F!sb$!s\-6Q8@!#?51!s\'G!s\+G!sh$!s\&:J!&$,4!#?2%Ef_!xEsSQ!{^'SfUfV!tI-!&n`]LfRf>fXp!$/831op+02<!{^|{f>!{^}!v=$!v4^S!&/P,!v?~!v?=f?!{^3!&j4$77!#7R$8AQ8!#P['!&lDIJQ!&kG1I!&p7GH!%iT-GQ!%iT$Q!&ne078!s^+!t[JL!t[3K!t[<Q!&mvHN!sx3M!sx6!sj0!&mS4OQ!&mS1NQ!&mE>!&l}4QQ!&l}1PQ!&lo0!&lO$!&lE-RQ!&lE1QQ!&l70!&ko$!&ke-UQ!&ke1TQ!&kW-!&kM-VQ!&kM1UQ!&k?:YQ!&k?1XQ!&k12ZQ!&k11YQ!&j{2\Q!&j{&Q!&jv:!%sz'12f0f]!v;'!se$^Q!&jh/pB!%o13!&jO%!&ik1@O1f\!sp0]Q!&jT@]!sg%]Q!&jFE\!sR%\Q!&j7$g01c2p!'#`&Cf?O4Q2!&$p'MQ7L!&0S/MQ7N!s73O!s73P!s73Q!s73R!s73S!wM%!s4&T!y}'!s$'!sS$1Q2sQ2mfDO!,K[&2!s5&!&$R%Df@!%}I$Q2nO!$}h+2kQ7VQ!&^|/Y!uN3Y!uN3Y!uN3Y!uN3Y!uN3Y!uN3Y!uN0Y!uN6f<!sD'LQ7YO3g01dPS:X!s9'[f0O4!sI'[!u'%!s4&b!s4$S:Yg01dlS:Z!v?$3Q6FQ!,f0'S:[Q6G!t`-c!un3c!un$S:\!s:1O!sK3P!s73Q!s73R!s73!uq-c!xA7!tj%!u-&mfJ!&VW$S:]Q!&VZ,J!xK+J!&^s+!t6-j!uG3j!x73j!uD$S:^!s:1P!sK3Q!s73R!s73!uG-j!uG6S:_Q!u3%e!u3&K!u3+K!&b9+!uh'nffO2S:`Q1CffQ2s!uM0q!uM3q!uM3q!wk3q!uJ$S:a!s:1Q!sK3R!s73!uM-q!uM8bQ!tt%g!tt%!sR&x!z>&cf;Q8>!s<'~!s<&d!t2-~!u23~!u23~!wV3~!u/$S:e!s:1R!sK3!u2-~!u24S:ff0O3!&G:%aQ:!+Q/$!#3M&O!#3M0!&8k'fO!&T:&S:g!#3P0:ff<g01eIS:h!tF&80!uh&i!th,80!uh280!uh280!uh280!wq280!ue$S:j!s:1!uh,80!uh6k!uh,33Q:f!uh0P!uh1P!uh+P!&Ls&S:l!uh&S:m!uk%f1f8O1Q:mg01ecS:n!sv,Q!sY%o!sy,Q!sy+Q!&O,&S:p!sy$S:q!u@-5!vT&r!s:1!vT15!vT35!vT35!vT35!vT&s!s:1!vT-5!vT6tO2S:uQ:o!sK'6!#5m%vf3!{C,8:!s<&w!t'-:!tr3:!tr3:!tr3:!{/28:!to$S:x!s7-!tr0S:yf0O3S:z!xI&2Q:v!xI0S!xI1S!wN+S!&KI$S:{O2S:|!xL+}!xL%S:~Q:yf4Q!{7,;!u\%;0!tp-;!#6C$;1!s:1!u_1;!u_3;!u_3;!wP0;!u\$S;!wQ/;3!u_$;4!u_&1Q:y!u_0T!u_1T!u_+T!&EY&S;5!u\';6!u\&;7Q;1f1!x:,!&AG'UfQO4S;8!uW&9!t|,;8!uW2;8!uW2;8!uW2;8!uW/;8!uW&:!uU,;!}V0!vn&!uR'U!u5%<!uU,U!uU+U!&I7&S;=!|^%;>O2S;?!#4I%;;f2!x3,!uU+VfRO4S;@!uU&A!tz-@!#9#$;B!s:1!uX1@!uX3@!uX0@!zg0S;C!#6o,}Q;;!uU0V!x%1V!uR+V!&Cc&S;D!x%+!$,h%Q;B!w~8WfSO4S;F!u;&!#@s,;F!u;3F!u;3F!u;0F!u;-S;H!wh-1Q!v<&!u9'W!u91W!u9+W!&F}&S;I!u9+J!u9'H!wb8XfTO4S;K!u9&L!to-K!#;F$;M!s:1!u<1K!u<0K!u<0N!wO-bQ;H!u<0X!u<1X!u<+XfT!u<'O!u<+P!u<'M!wO8YfUO4S;Q!u$&R!to-Q!u$3Q!u$0Q!u$+S;S!yO1M!t~0Y!ta%T!u%,Y!u%+Yf!&H5%S;U!{~&VO2S;W!u+'S!wB8ZfVO4S;X!u+&Y!ts-X!#99$;Z!s:1!u/-X!u/-[!u/-|Q;S!u/0Z!w/1Z!u++ZfV!#Kp/S;\!t~'Z!w+8[fWO4S;]!tj&!#FK,;]!tj0]!tj&S;_!xq1Z!th0[!th1[!th+[fW!th2!-E@%Q;_!vh8\fXO4S;a!th&b!th-a!#:v$;c!s7-!tk&d!tk-{Q;_!tk0\!tk1\!tk+\fX!tk2e!tk'c!vU8]fYO4S;f!tW&g!tW'f!#7@%h!x+1!#DO0]!ym%i!tX,]!tX+]fY!tX-S;jO2S;k!t['h!vH8^fZO4S;l!t[&m!t['l!t[&n!t[-zQ;h!t[0^!v21^!tX+^fZ!v22o!tU&!v,+;l!#BL$;p!wc-l!#=}%q!s:1OO3S;r!s:1PO3S;s!s:1!|E$t!s:1!xo$uQ2kQ;mQ;!v6$vO2S;wO2S;xO2S;yO2S;zO2S;{fFO!%|%%!s+$!%FV$!%Fb$b!s8-}!s8,!%F\$!s8%!%az%!%Fn%S;|!#IZ&qQ!s2'f0O!%Fi$!%G510134!s+$7f`O5!s0$8!s+$9f7!s6%!+x^'g!s6&Zf!&[$97_Q7`!#Nx$7aQ!',$$:!#3S,7b!#Lj2b!#Lj2b!#Lj2b!#Ns2b!#Lg2b!#Lg/b!#Ns5!&\3+N!',W$!#VQ%NQ7cf0O4Q:\!sG'i!xv&}Q:Z!#TB&_!#TK2L!&zZ$S;~Q!&z],L!zC+L!'&h+Q:bQ!sM%g!sM&M!sM+M!'+N+!#Re+hO2S<0Q1Cfh!#Re'!#Ni%!tp%x!vb3x!vb3x!vb3x!z_%<1!s:1R!sK3!ve-x!ve6S<2Q!ti%i!ti%:if=Q8>Q:rQ:t!#Pk0i!u-$oQ:q!#P=+tf>!#H#,6!}<%<!tR$!#I6%!s@+!#Jc06!#H&26!#H&26!#H&26!#3]$<4!s7-!#LW2<5!#P,0!}v%!#3i&R!#3i0!&]c'!&bv$O1O2S<6!#Ro1vf1Q!#K\-~Q:yf2Q!#I6,;7f1f:O1Q;6Q:nQ;<Q;>!u,,;8!v3&7!s:1NO3S<8Q2kQ;9Q;;O2S<9O2S<:O2!si$A!#NW-;F!#4f$<;!sW$GQ;HO2S<<f0O3S<=!#H=+AQ!#Br&S<>Q<<!#Lf-;K!sk&?!sk$LQ;NO2S<@!sk%A!#@&'<<Q!#AI&S<BQ;L!#9o-;Q!#6+$<C!sk$RQ;SO2S<D!#E&0LQ!#@,'<D!#8y-;X!se&E!se$YQ;[O2S<F!#=`/<DQ!#>l+Y!tL0]!{]&G!se$^Q;_O2S<H!#B:0YQ!#=i'<!#Eo/;a!se&I!se$bQ;dO2S<J!#;j/<HQ!#<c+b!tL0f!#8P$<K!se$gQ;!~8$L!#?m0bQ!#;m'<L!tL%;uQ;v!#>N/<LQ!#:d';m!#=p7_f[O4S<!#ga$S<N!sF&<!#gd$S<O!#=p0m!{P0_!{P1_!{P+_f[!#<;0<!#F|&<O!#=j7`f\O4S<!#FW$S<R!tU'!#FZ$S<!#FV-zQ<O!tU0`!tU1`!tU+`f\!tU2!-;o%!tP,<Q!#aY1<Q!|D&U!s:1!{:$V!s:1!yz$W!s:1!xh$X!s:1!x=$YQ2kQ<RQ<!{1$ZO2S<!zT$\O2S<]O2S<^O2Q8>Q<UQ<^fFO3!#=o`S<_!#3T%;>Q!s2'!#=c'!#>6/!#=o;b!#=o19!#=o1i!#=oCfQ7g!#=o%hQ!':</i!w?+;}!s=1!#:30i!#:32i!#=o2i!#:02i!#:0/i!#=o?O!':|$!#=o%OQ7j!#=o$^!sG'p!xj&`!#=o,b!#=o2N!'0Y$S<aQ!'0\,N!zH+N!'87+Q<2Q!sM%iQ:g!#=X-jO2S<bQ1Cfj!#=X+iQ:kO2S<cQ!sA%k!sA%<3f?!#_90LO3S<d!sZ$wQ:yO2S<e!#<I/<3Q!#]E&Q<ef@!#]B0!se$f!wU$0Q;3O2S<g!#;+/<eQ!#[N&Q;0!#3S$<8Q<9!sL-2!sc$!#YB&<9!#5m/@!|g&h!t3$AQ;CO2S<i!#7z/<9Q!#WX+Af1Q!#9m,!#9a$2Q!#9;-Bf1f<O1Q;PQ:nQ;TQ;!}Y-;!~:%S<j!s:1!tT$k!s:1!xQ$!z]$<CQ<DO2S<mO2S<nO2S<oO2Q;TQ<E!#;t/]!~_&p!s\$GQ<HO2S<q!#;/$r!uI,E!#8w'S<sQ<q!#;t/a!sk&t!sk$IQ<JO2S<u!sk%v!#:K+q!#8}'S<wQ<I!#9$2QO3S<x!sk$KQ<LO2S<y!#:N/<I!#9$,y!#9$%tQ;w!#:50y!#9$,u!t3/<!#ye$S<z!t3$NQ<OO2S<{!#:50uQ!#88+{!t3%<YQ<Z!#:50{Q!#7/'<R!#:57af]O4S<|!#8^%}!tS'|!#8^%~!u+1!#X|$!#8^&aO1O2S=0!#8a+a!}?+af]!#Q#-=!sP$!#Be&<~!#:;7bf^O4S=3!t[%=!#DH&=3!t[%=5!#:;0~!t[0b!#:;0b!tX+bf^!#:;0=6!#:;2=3!#:;1=3!z|%=7!s:1OO3S=8!s:1PO3S=9!s:1QO3S=:!s:1RO3S=;Q2kQ=4Q=5O2S=<O2S==O2S=>O2S=?O2S=@O!v9$=7Q=@Q8>Q=8Q=?!#:D$!#:FTS=A!~3&;VQ!s2'!#::'!#QV;!#:F;d!#:F1;!#:F1k!#:FCmQ7n!#:F%oQ!'DW/p!#y:2p!#M^'<`!s=1P!sN3Q!s73R!s73!#:F,p!#:F?P!'EP$!#:F%PQ7q!#:F$a!sG'w!xa&B!#:F+<!#~\3P!';m$S=C!#9]$:lO2Q<cQ!s6%kQ:p!#:/-lO2S=DQ1Cfl!#:/'<3Q<!y;$EQ!sA%m!#:/%ffAQ8>Q<7Q<:!#9n0f!#8a,:fB!#8a0LO3S=F!t$$hQ<iO2S=G!#9n0:!#8a+<h!#5N/F!{t&H!se$;Q<!zw$I!#://<h!#Ks'Q=I!#://K!se&J!se$?Q<@O2S=K!#://=I!#Km'Q<?!#;<%lQ<m!tr1?!#KQ,m!#KQ2!}T$L!t3$EQ<FO2S=M!#7B0m!#KQ+<Ef1Q!#95-sQ<qf2Q!#8[-wf1f>O1Q;eQ:nQ;iQ;!#;$-f!vs&N!s:1!ua$O!s:1!th$P!s:1!y[$Q!t|$xQ<yO2S=RO2S=SO2S=TO2S=UO2!tC$t!#;U-<!$3f$S=V!sa$zQ<{O2S=Wf0O3S=X!ub+;t!#8q'S=YQ=W!#;U$<XQ<[!sR%Z!#7~'=W!#8w'S=[Q<!#Nd/<|!#4j%\!t?$}Q<~O2S=]!#://<YQ!#8+'=]!w_%=;Q=<!#://=]Q!#6{'=4!#:/7cf_O4S=^!#8R%_!sF&=^!#8R%`!#://=!$7c$!#8R&c!#8R0c!#8R'cf_!#8R1!-^%%Q=`!#:%7df`O4S=!#]P$S=!#g8&=!#]S$S=!#g6-zQ=`!tU0d!tU1d!tU+df`!tU2e!#:%3b!#:%2!#_y$S=f!s:1!yi$g!s:1!yi$h!s:1!yB$i!s:1!x=$!{1$=cQ=dO2S=kO2S=lO2S=mO2S=nO2S=o!#:%%fQ=o!s/$gQ=nQ8>Q=hQ=m!#:2&!#:4HS=p!|w&;jQ!s2'!#:$&!#ddH!#:4;f!#:41=!#:41m!#:4CtQ7u!#:4%vQ!'O-/w!#:42w!#`l2w!#M_'=B!s=1Q!sN3R!s73!#:4,w!#:4?Q!'P8$!#:4%QQ7xf0O4Q<1Q:e!#9~,c!#9~2R!'GK$S=q!#9T$<6O2Q=EQ!s6%mQ:|!#9~-!xd$rQ1Cfn!#9~+fQ<gO2S=sQ!sA%o!sA%=FfC!#8q0!vF&=HQ=IO2S=!#bO0=F!#8n,tfD!#8n0LO3S=u!se$JQ=KO2S=v!#8H/=t!#8n+=J!#8n%kQ<n!#9{/=J!#8n,n!#8n2!|U$w!t3$LQ=MO2S=x!#9{/<n!#8n+=L!#]A2!}$$y!v2$pQ<qO2S=z!tr1L!#]A+=z!#]A2!se${!se$tQ<uO2S=|!#:</=z!#]A+<t!tL%=QQ=R!tr1t!#J~+=R!#J~%sQ;x!#76/=R!#J~,tf1Q!#8h,!#8\$2Q!#8O-[f1f@O1Q<TQ:nQ=0Q=!#hY,<|!#ZZ2|!{k2<|!uV&}!s:1PO3S=~!s:1QO3S>0!wL$\Q=]O2S>1O2S>2O2S>!{g&!tP$;!#;=-=^!#4e$>4!s`$_Q=`O2S>5f0O3S>6!uo,;Q!#8&&S>7Q>5!#;=$=jQ=k!sR%8!#:,'>5Q!#7#&S>9Q=!#w:8efaO4S>!$4c%>!+1f&>!$4c$S><!#:00!#w:0eO!uR$=!#8\+e!#8\'efa!#M9->>O2S>!#CG&><!#:67ffbO4S>!$-T$S>A!t['!$-W$S>B!#:6/><!t[0f!#:60f!tX+ffb!#:60>C!#:62>@!xr2>!#Ve%>D!s:1OO3S>E!s:1PO3S>F!s:1!xu$G!s:1!xO$HQ2kQ>AQ>BO2S>IO2S>JO2S>KO2S>LO2S>M!#:6$>DQ>M!s/$EQ>L!s/$FQ>KQ8>Q>GQ>J!#:?+!#:A<S>N!{|'1Q!s2'!#:5'!#x#S!#:A;h!#:A1?!#:A1o!#:AC{Q7|!#:A%}Q!'Zl$:dQ:f!'ac1~!#8t+RQ80!#L&$jQ:s!#8t+=E!#8t2T!'RH$S>O!#8J$;5O2Q=sQ!s6%oQ;=!#8t-pO2S>PQ1Cfp!#8t'=FQ=GO2S>QQ!sA%q!#8t%ufEQ8>Q<jQ<o!#8^0u!#7Q,ofF!#7Q0LO3S>R!t$$wQ=xO2S>S!#6j/<o!#7Q,w!#7Q2!zW$T!se$yQ=zO2S>U!#8w0w!#7Q+>U!#7Q2!se$V!se${Q=|O2S>W!#7'/>U!#7Q+={!#7Q%PQ=!tr1={!#7Q,!$1N%;rQ;!#[w0=S!#7Q,s!#[Q2!|I$X!tY$VQ=WO2S>Y!tY0;s!#[Q+>Y!#[Q%WQ<\!#8^/>Y!#[Q,X!t3%>0Q>1!tY0<X!#I<+>1!#I<%:Q==!#59/>1!#I<,;f1Q!#6},!#6q$2Q!#6d-9f1fBO1Q=eQ:nQ>=Q>!#vO,>:!#3^2:!#9R1>!$EI2>!$EI2>!$EI$S>Z!s:1RO3S>[Q2kQ>;Q><O2S>\O2S>]!#B@+!t]$!#wC/!#6i'gfcO4S>!#KP%>!#KP&>!#KP%>`!#9E$a!v6,!$?T$!#6l&g!#6l0g!#6l'gfc!#6l1b!#9{&cQ>`!#c=-!t[+hfdO4S>d!t[&e!t['d!t[&f!t[%g!#8I+!#KY0h!t[1h!t[+hfd!t[2h!t['i!#8L,d!wl3d!|4&j!s:1OO3S>k!s:1!{%$l!s:1!wu$m!s:1!wu$n!wu$eQ>fO2S>oO2S>pO2S>qO2S>rO2S>s!#8L%jQ>s!s/$kQ>r!s/$lQ>q!s/$mQ>p!{H$nQ>o!#8U-!#8W0S>t!zu'>Q!s2'!#8K'!$1X_!#8W;j!#8W1A!#8W1q!#8WB82Q83!#6s$84Q87Q:u!#8O+SQ85!#8O+SQ86!#JE$4Q:x!#8O,s!#8O2V!'`k$S>u!#7}$;DO2Q>QQ!s6%qQ;I!#8O-!wM$vQ1Cfr!#8O+uQ=vO2S>wQ!sA%s!sA%>RfG!#7B0!y^&>TQ>UO2S>!#F7-aQ>R!#7?,xfH!#7?0LO3S>y!se$VQ>WO2!#6n/>x!#7<+>V!#7<%OQ=T!#8I/>V!#7<,T!#7<%qQ;!#IB-1Q=T!#7<,r!#7<2!{M$z!tV$XQ>YO2S>{!tY0;r!#7<,!#kg&VQ<!#Y+-}Q>!#kg-W!u#&~Q>!uM/1Q<W!#7<,2!#7<%9Q=>!#8002!#7<,:!u#/=^!|~&|!u#$4Q>5O2S>}!#9|0:!#G^'Q>}!t3&iQ=l!#8I0}!#GX'Q=j!#9=%[Q>!#9c0=jQ!#FF+\!sr%>HQ>!#ag,2{Q>\Q!#E='>Af1Q!#6I-cQ>`f2Q!#5#-if1fDO1Q>hQ!$Z3-i!#H0$~!#53+i!#53'ife!#H0-?!$U9,!#6X'ifeO4S?1!#571?1!#9}1?1!#9}1?1!#9}1?1!#UI1?1!#UI1?1!#7f$?2!s7-TO3S?!#UO1Q>~!#8S5jffO4S?4!ty34!#72$?5!s:1OO3S?6!s:1PO3S?7!s:1QO3S?8!s:1RO3S?9!s:1!u0$:!s7-!u0$;O2S?<O2S?=O2S?>O2S??O2S?!#o/%?5Q?@!s/$6Q??!s/$7Q?>!s/$8Q?=!s/$9Q?<Q8>Q?:Q?;!#7W0O3S?!&5z$|Q?0Q!s2'!#7M'!#7G$z!#7Y}l!#7Y1C!#7Y1s!#7YC8!&Xq'89Q2!#yy$dQ<e!'uT1:!#7a+TQ8;f0O4Q;2Q;:!#7a+>Q!#7a2XO1frO2S?B!#77$;OO2Q>wQ!s6%sQ;U!#7a-tO2S?CQ1Cft!#7a'>RQ>SO2Q!s>%u!#7^%yfIQ8>Q=NQ=U!#7H0y!#6>,UfJQ:hQ;pQ;!#5W0=U!#6>,q!#6>2!|h&>zQ>{O2S?!$9#-2Q;q!#6;+?!$9#%!$0{$!#5m-?D!#6;,!#8<&}Q>3!tV0<V!#6;,3!#5-%8Q=?!#7/03!#6;,9!#6;2!~D&>|Q>}O2S?E!#8x09!#68+?E!t0&hQ=m!#5j/?E!#68,i!#68%ZQ>!#8_0=i!#68,!#je%!#R&$!#7+/]!#68,H!t|/>^!#3x'>_Q>`O2S?!$<<0>HQ!#EE&Q?F!t0&nQ>!#N[-{Q?FQ!#D6&Q>e!t0%?2Q?3!tV1e!t7$~Q?0!$AX'?!w&&!~$%!sT,zQ?!#4a$!#7^&j!#Eh0j!#7['jff!#Eh0?G!t&%f0fDO1Q?G!#8N/kO1O2S?H!sq,k!sq+kfg!#8N/IQ!#8N4kfgO4S?J!#6S2J!#8N2J!#8N2J!#8N2J!#8N2J!#8N2J!#fq-?J!#fq5Q?H!#8H5lfhO4S?K!ts3!#vX%?L!s:1OO3S?M!s:1PO3S?N!s:1QO3S?O!s:1RO3S?P!s:1SO3S?Q!s7-TO3S?RO2S?SO2S?TO2S?UO2S?VO2S?W!#8H%LQ?W!s/$MQ?V!s/$NQ?U!s/$OQ?T!s/$PQ?S!s/$QQ?R!#8H4X!yS'IQ!s2'!#8H~!#8H1n!#8H1E!#8H1u!#8H@tQ8<Q=s!+$491!'}|;!sFC1!sF~!sFz!yf,7U!#p`2U!#p`2U!|x27U!$'y2U!#pk2U!#pk2U!#pk/U!#pk61!#=6&!#3R'E!#4B0E!#3O'EfA!#4B/!&g<$!+fN$S?YO!&x9&2oQ?Y!sN$!%@nc!&OkH!s%$!&@R=4=O!&@R1!sM54;!-z?%!%\N1O3S?Z!&^7@<!&?#+!,_V/!%\/+G!s1+6b!,_z2!',/93Q6a!-wm4!t00f4Q6`!%\rH!-w^W!&-e$!-Hu'!$tW$?[Q9sO3S?\!&5uM!%Zx%GQ9wO3S?]Q4[Q?[!%[%K!&1sE!%[KU?[!%_$S?\!%^r~!,bp%!t`Q]!t`~NQ!-j~%!um'S?^!%^T0!&[g+!%[V~!%[V-!s+$A!~vN!#51$6!/pk'12f7!-@{&O2!%[{+<!&x7+6!&Xy$10Q:TQ1Cf;!%[q$<!#@'%10Q:Uf@O2!%[d1f!#C%%!s+\!%[im!s+$A!&[f$6GQ2rQ2nQ:{fmQ!%+W&!%P+Sf=fffgf@frp+01np+027p+02@p+02Ip+02VO!%OT$!&2b_i3J5cst!'ia$3!sY$3Ei3K3Hx!&2k$Ki3L5HinP!s5%!so$3K!y-$Uf^!'-m5]f0fY!+;}~!+;}F!+;xj8CQ!%IU$H!%Q@&!%R>,!%Q_,IQ!+:q%!%K_'L!sE%!+;b6!'2y'12!+_1%!{N$!s]$NQ!+;b?!+:w0L!sa0MQ!+;[<M!tA%MQ!+;N;!'50'FO!%K9$f?p!/<022sQ3N!~6%8F!#?}'!#?\~!#?\-!#>WB;!s1'nf;!#>W/;!#=l2!-`G,!sQ2!#>\:!#?5';!&XW8!tG%E!sE/!%uR0!#>s~6f!#>$%_!%rcM!%tM'9tO3S?`!#;R/!#>c~!#>c>6f!#@uM!/66$?_!#=%~!%xG%!t`Q`!t`c?^Q4w!wJF!&uvC!&u>~!&u>76k!%th4!#@:~!s+$!#@4Q!#4z$5[!#@1-Q1i!&t#$!#@2-;!#@2,q!#@26!'5E%O2Q!%tj3!&tf]!#@+l!#?~7fZQ3!,riVf<fSfTf=f_!%qF56!'iF$!&tC,!%h_`i3M3Hcn!s3$M!xM$!+xl$!#?S2Mf0fI!'GB~!'GB~!'GB~!'GB2N3HC!#CB$NpB!'GH+t!'Ff&n!v4'!vJ@0!vjJ3GQ5hQ2jO!,I=%!#?N$\Q1`ei3O3Hrd!sL$!x4%!sx%1Q1aei3P3Fa2!sC$Pi3Q3Fa!#ii$Q!xJ?212Oi3R4Am_v!sT$Ri3S4Am_g!s4$S!y-Ci3T5Am_or!sU$T!sUEU5Am_df!sU$U!sUEV5Am_l!sU%V!sU+1!sU;W4Am_W!sT$W!sTEX4Am_P!sT$X!sTEY4Am_I!sT$Y!sTEZ4Am_S!sT$Z!sTE[4Am_Z!sT$[!sTE\4Am_!zJ%\!sTE]4Am_F!sT$]!sTE^4Am_C!sT$^!sT?!yO%_3Chi!|%$_i3`4CNF3!sa$`i3a4CNF!zM%a!xVEb4CNF!zn%b!znEc4CC'!t8%ci3d4CC'!t8%d!t8Ee4CC'!t8%e!t8Ef3CS!t7%fi3g3CS!t6%g!t6Eh3CS!t5%h!vfEi3CZ!t5%ii3j3CZ!t5%j!t5Ek3CZ!t5%k!uDEl4Cs!/vS$3li3m4Cs!/vo$3m!t7En4Cs!/wS$3n!sTEo4Cs!/x7$3o!sT'1!uu:o").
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
