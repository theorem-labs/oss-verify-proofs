(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                  , after build a3d: NPw unfolded, whatever w's name (a3d) (1) *)
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 1 theorem(s) renamed _N with the lead's statements given back: arm_HCRC_simA *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHcrcA4.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (H3, inflate() on ASan, the HCRC arm,           ): HCRC's tail with no header record, at the relation
   level: from +0x2cf4 (next in s5, INITBITS done or not needed) to TYPE's arm. InflGzHcrcA2.ihc_tail0 (next to frame
   496, `jal crc32` with a1 = 0), AUB21/Ck6aNullF's crc32(0, NULL, 0) in crc32's frame below CSP, ihc_after (state->check
   := 0, strm->adler := 0, mode := TYPE), then InflHead6a.ia_head_entryN. Helpers: mfa0_stk (a callee's stack writes are
   MFRAMEA0's), lmemA_ckad (LMEMA across the check / adler stores, InflA_LvR2a.lv_T3A's argument).
   r2 (       , COMMENT): hcrc_coreA takes LMEMAN (frame 496 stale) and runs on LMEMA at irset_next r n0.
   zlib 1.4 (mmap-port           ): the tail reads &head's shadow from frame 504, so hcrc_coreA / hcrc_tailR take
   ENTRYA's frame-504 cell where 1.3.1 had x22; next stays in s10 across crc32(0, NULL, 0) and goes to frame 496
   after it (InflGzHcrcA2.ihc_after), so hcrc_crcR starts from the stale-next LMEMA and chains check, next, adler
   and mode (lmemA_adl, the adler half of lmemA_ckad). lmemA_ckad states its memory written out (lv_memK
   unfolded; its users unfold lv_memK anyway). hcA_land_mod32 / mfa0_stk / cell_lo moved to InflGzLibA; the
   imports are cut to what this text uses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aNullF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHcrcA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflArmLib6 InflGzHcrc3.
(* HNE-2 A7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmN6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflGzHcrcA4 () := KReplay.lz_vm "#$wWI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state!t-u5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!vx=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!xx,4Init9Datatypes6option00I<!vtT4D17b3DUA3Tr23J6A9InflCtx6a5LMEMA00K!wrr2iw01C!typ3LXA!v=25Logic2eq00C!u7r7is_mode!s~s4HCRC!u=83and00C56Stdlib6ZArith6BinInt1Z2le!{3>Z01!txs8is_check!ta>t!sB<3pow!t~@2!y4g!u#$GzHcrcA33hc!wut6ir_put!s}wo!s}yre!s}t5ir_inC!zs8no!xr=4land!}Owwrap!s~ur_hold!#4cp5LFIXAC8!tzUPropExec4getrK!#90C!#:E,!we-4True01C9!tNT2E1:SymEx2Expr2zw!~H=ad!vSsca_I!#7xur_nex!|+t3w_r!zKxave!s~wbits!s~wleft!xvuZP!szg;InflA_ClR1a3RG!#?-:x00I!|9U4LibA5ExecF7mstepsF00!u+dD6A6Segs6a8s6a_segs!#3M_mkst!#<ar26ihc_E2!ucn7s6a_rom!y`q7pca_arm!~ZtBAD!txq6ENTRYA!tws9iset!#FOw9ic!t%$sg!t$f6ZIfaceGMSG_header_crc_mismatch!y'rMFRAMEA!x/rca_CSP!#5`tsp!twrfa_ofAC;!s{a7ShadowA3SHB!ukuNF!tnk9s!s-$_of!ttq4ca_S!uouR0!szuFK!wgvI!szvO!#3Ql7arr_g!#M&t8ic_in!#P%u3w_c!vqg:InflA_G4La6ia_lay!#I8;6modulo!#AK8or00!}:dLayoutA8amem_rng!yJria_P!|>v!szi!wO2fpFC!#E:_3!v^j!tf4S!s|r7!s|%s!#PH<div!u@xZ!u@xZs!yyrla_sh!{qtsh!#=jk4shz0!#>_kshz!}ZuWN!szv!#@Wq9IA_LENFIX!s~q:IA_DIST!t#t8IA_ORDER!#4XU3Lib3Arr4u8ro!ufria_hbuf_sh!zSc6StackA8stk_!{K$!twp7IA_CSTK!#?[ts_w!#Z^v4HE!#R#r:live_modeA!u}wflags!#mw?3!#9n<op!#ges6ic!#Rbi!s}0;is_havedic!#_Cq6bk_ok!wbt7is_back!s~s5FLAGSK!#{e:4list02I4!xa&9micromega:ZM!s1';!xv%!t\$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB1I!sFA!w876VarMap1!x&9!sD,!sb75Tauto8GFormula08I!vQC7!sQ'0C!su;5eKind!u@=uni!t\?4kind!vt8!t|36!sJF4K!uHL1!yg>5PExpr!{+F3Op2!spG!xx>!v>$!uvG5!sJF3!t6<!$/5&!uJJ3!sMI5!y,<8B!tb&!sH6!|>-CZ!sT$Checker_sound!#w?72eq!|>?bool00K!sFA1!tZA=!tZ0!sR6!|l&4find!#LHuc!#DkVJ6S8IS!#V,$;isl_scalarsK!srb7is_ptrs!$/Mt!#jx$head!#[Pus!#LKthdC>!sze!#rd-43FXG2HT7cell_lo!xfc8isl!$'i$!zr5;ZifyClasses;rew_iff_rev!#]R2Peano2le!#887!sk/5mkrelI!#;k?!$6S<6of_na!$/$34Znat5Nat2Z6inj_le!#;A?!$&~Y6MemRel4cell!#Fj<mul!$1076eq_ind!s_<9mod_small!v`B9and_morph!sOB!t@$ff!t\88!x6%f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!y2Eapp!v@<>pow_pos_nonneg!#dm7!$0O$!yW=:pow!sf&!t[69SatDivModCZ_mod!sP&!sWJdiv!sW1!#=oD7!}rc9isl!$>4A9land_one!#aO<=pow_le_mono_r!|J@3!uKE3!#aDq5ia_fs!#=m8or02!#=m<prod!#=m>!sF$1!~&=sub!#[/qca_flush!z{85False!u#4!ua,!#?h+5Lists4List2In!#^}q!w6$lotsC!$:e?;bv_unsigne!#@^q8la_map_f!z'E4!tHyS!#648!#7j$_r!tCdD6A9!#e~$Sym=!#{q'_div!w;A4BvWf!~#=mod_pos_boun!w[z!#l[g!$4D/;ihc_chk_ba!u&h!$94%Tab2a6itab_D!$71U7CatExec6wbytes!$Wl:?!s<26BvBase=Z_to_le_!sc%!#?WW9!$CW$Tac6reg_in!#KgA2!#6wkMemS6a:lmemA!$Bcw6wset!|Vf!u#19!u#%ms!#wWg4MsgA:msgA_addrs!uzyc!uzr>!uz%upd!$95w!u'%s!}]nClR8a7LXA_chg!#WKE7!#;e73and!#U8-!$`e<0!#8%79False_ind!#9jD6!wylHead6a>ia_head_entryN!#R6sMEM!#8Yqpca_di!$;$h8InflFr6a8!$=v%N!#Z`9x!#NwW!$'P,=!$Id%_trans!u2p=!u2&!t%m!#G#'Sa;!t''of!#v7lMem6a=!$?:$!#>m$!#XKq7IA_SAVE!v'r!y<'0!#41mLlLib6mfa0!$>Yh!s}5Z!s}yF!s}s9!s}$!#Uo$!#?R96length!#Y:Y!$]:%!sj%_!#A[/'!}Hp!|C'N_of".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HT.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac cwo := apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia
                                             | rewrite length_Z_to_le_bytes'; cbn; lia].

  (** the adler store keeps LMEMA (the second half of InflA_LvR2a.lv_T3A's argument) *)
  Lemma lmemA_adl : forall (s : inflate_state) (c : icall) (r : iregs) (MK : word -> option byte) (A : Z),
    LMEMA v (mkW s c r) MK -> 0 <= ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    LMEMA v (mkW s (icset_adler c A) r) (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)).
  Proof using C.
    intros s c r MK A K1 Hput HA.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (icset_adler_fieldsA c A) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ K1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZ : izsA v (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)) (icset_adler c A)).
    { unfold izsA. rewrite E1, E2, E3, E4, E7, E8, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia | cbn; lia] | cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) ->
                 wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A) x = MK x).
    { intros x Hx. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia). reflexivity. }
    pose proof (lmemA_zw v (mkW s c r) (icset_adler c A) MK (wbytes MK (zw (ZP + 96)) (Z_to_le_bytes 8 A)) C K1 HO
                  ltac:(intros x Hx; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K2.
    cbn [wset_c w_s w_r] in K2. exact K2.
  Qed.

  (** the check and adler stores keep LMEMA (InflA_LvR2a.lv_T3A's argument; the memory is InflA_Lv3a's lv_memK
      written out) *)
  Lemma lmemA_ckad : forall (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte) (A : Z),
    LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> 0 <= A < 2 ^ 64 ->
    LMEMA v (mkW (iset_check s A) (icset_adler c A) r)
      (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 A)) (zw (ZP + 96)) (Z_to_le_bytes 8 A)).
  Proof using C.
    intros s c r M A HM Hput HA.
    pose proof (lmemA_upd_check v (mkW s c r) M A C HM ltac:(cbn [w_r]; exact Hput)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    exact (lmemA_adl (iset_check s A) c r _ A K1 Hput HA).
  Qed.

  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.

  (** from `jal crc32` (a1 = 0, ra = +0x2ca8, s6 = left, next in s10, frame 496 stale) to TYPE's arm:
      crc32(0, NULL, 0) in its frame below CSP, check := 0, next to frame 496, adler := 0, mode := TYPE, the
      dispatch head (shared by the tails with and without a record) *)
  Lemma hcrc_crcR : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R R2 : bvmap 5 word) (M : word -> option byte),
    LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> getr R 23 = zw (ZP + 96) ->
    (forall q, reg_in q [1; 10; 11; 12; 13; 22]%bv = false -> getr R2 q = getr R q) ->
    getr R2 1 = zw ihc_RC -> getr R2 11 = zw 0 -> getr R2 22 = zw (ir_left r) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R2 (zw AddrA.f_crc32) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEA v (ir_put r) (ir_put r) M M'.
  Proof using C FP.
    intros s c r0 r R R2 M HM HX RG Hm Ep Eo Er Ei HF HV H27 Fr2 B1 B11 B21 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_FK v C) as CFK. pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn' & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    (* ---- crc32(0, NULL, 0) in its frame below CSP ---- *)
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk2).
    destruct (crc32_null_run6aF_ok RNG M R2 CSP (zw ihc_RC)
                ltac:(unfold CRC_FR6A, IA_CSTK, HIGHMEM_LO in *; lia) ltac:(lia)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM); unfold CRC_FR6A, IA_CSTK in *; lia)
                (la_inv _ _ _ HM)
                ltac:(unfold CRC_FR6A; exact (proj2 (stkk_split M CSP 18 Hm8 H16 ltac:(lia) Stk2)))
                ltac:(apply ret_ok_even; reflexivity) B1
                ltac:(change (reg_get R2 2) with (getr R2 2); rewrite (Fr2 2%bv eq_refl); exact F2) B11
                ltac:(eapply rng_sub; [exact Rcs | unfold CRC_FR6A, IA_CSTK in *; lia | unfold CRC_FR6A, IA_CSTK in *; lia]))
      as (R3 & M3 & MS3 & A10 & A2 & Fr3 & AG3 & GR3 & INV3 & STK3).
    pose proof (lmemA_stk v (mkW s c r0) M M3 18 C HM ltac:(lia) AG3 GR3 INV3 STK3 ltac:(cbn [w_r]; lia)) as HM3.
    (* ---- back from crc32: check := 0, next to frame 496, adler := 0, mode := TYPE, the dispatch head ---- *)
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 392 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C392.
    pose proof (ia_fs v _ M3 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416.
    pose proof (ia_fs v _ M3 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ M3 456 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M3 464 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C464.
    pose proof (ia_fs v _ M3 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ M3 472 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (C448 : cell s6a_segs M3 (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880)).
    { pose proof (ia_fs v _ M3 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as K.
      rewrite ShadowSym.shadow_of_div in K. exact K. }
    assert (WF3 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M3 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM3); lia).
    assert (WS83 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (WS403 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia).
    assert (WZ963 : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M3 y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM3); lia).
    try (change (reg_get R3 10) with (getr R3 10) in A10).
    pose proof (ihc_after M3 R3 FA S ZP) as W. iaA_feed W.
    specialize (W 0 (I0 + ir_next r) (ir_left r) FK). iaA_feed W.
    destruct W as (R4 & MS4 & D1 & D10 & D31 & D28 & D29 & D7 & D30 & Fr4).
    (* ---- LMEMA, LXA, LFIXA at the dispatch head, for the new state ---- *)
    pose proof (lmemA_upd_check v (mkW s c r0) M3 0 C HM3 ltac:(cbn [w_r]; lia)) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_next v (mkW (iset_check s 0) c r0) r _ C HMa Ep Eo Er ltac:(cbn [w_r]; lia)) as HMb.
    cbn [wset_r w_r] in HMb.
    pose proof (lmemA_adl (iset_check s 0) c r _ 0 HMb Hput ltac:(lia)) as HMc.
    pose proof (lmemA_upd_mode v _ _ TYPE C HMc ltac:(cbn [w_r]; exact Hput)) as HM4.
    cbn [wset_s w_s w_c w_r] in HM4. change 0 with icrc32_init in HM4.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX4 : LXA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)).
    { apply (LXA_chg v s c r0 _ _ _ HX); try reflexivity; try (rewrite ?Er, ?Ei; lia).
      - rewrite Hm. unfold HCRC, HEAD. lia.
      - rewrite Hm. unfold HCRC, BAD. lia.
      - cbn [is_mode iset_mode iset_check]. unfold live_modeA, TYPE, SYNC. lia.
      - cbn [is_mode iset_mode iset_check]. unfold bk_okA, TYPE, LENEXT, DIST. split; intros Y; discriminate Y.
      - cbn [is_mode iset_mode iset_check]. unfold TYPE, FLAGS. lia.
      - pose proof (icset_adler_fieldsA c icrc32_init) as (_ & _ & _ & _ & _ & _ & _ & _ & E9 & _). rewrite E9. lia. }
    assert (HF4 : LFIXA v R4).
    { unfold LFIXA. iaA_keepr. repeat split;
        first [assumption | rewrite A2; reflexivity | rewrite D30, ShadowSym.shadow_of_div; reflexivity]. }
    destruct (ia_head_entryN v C RNG (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)
                R4 _ FP HM4 HX4 HF4
                ltac:(cbn [w_r]; iaA_keepr; exact V24) ltac:(cbn [w_r]; iaA_keepr; exact V26)
                ltac:(cbn [w_r]; iaA_keepr; exact V19) ltac:(cbn [w_r]; exact D29)
                ltac:(cbn [w_s is_mode iset_mode iset_check]; unfold HEAD, TYPE, MEM; lia)
                ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_r]; exact Hnx))
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split.
    { eapply mstepsF_trans; [exact MS3|]. eapply mstepsF_trans; [exact MS4|]. exact MS5. }
    split; [exact HE5|].
    (* ---- the frame: crc32's window, the check / next / adler / mode stores, then the dispatch ---- *)
    cbn [w_r] in MF5.
    eapply MFRAMEA_trans; [| exact (MFRAMEAN_of v _ _ _ _ MF5)].
    apply MFRAMEA_of0.
    assert (MF2 : MFRAMEA0 v (ir_put r) (ir_put r) M M3)
      by exact (mfa0_stk v C _ _ _ _ 18 (mfa0_refl v _ M) ltac:(lia) AG3 GR3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
    apply (mfa0_S v C); [exact MF2 | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
  Qed.

  (** the tail with no record, from +0x2c34 (next in s10, &adler in s7, frame 504 = (S + 56) >> 3) to TYPE's arm *)
  Lemma hcrc_tailR : forall (s : inflate_state) (c : icall) (r0 r : iregs) (R : bvmap 5 word)
                            (M : word -> option byte),
    ca_hd v = 0 -> LMEMA v (mkW s c r0) M -> LXA v (mkW s c r0) -> RGA v (mkW s c r) -> is_mode s = HCRC ->
    ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_in r = ir_in r0 ->
    LFIXA v R -> LVARSA v (mkW s c r) R -> cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    getr R 23 = zw (ZP + 96) ->
    0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw ihc_T2) M s6a_rom) (mkst R' (zw (pca_arm TYPE)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r) R' M'
      /\ MFRAMEA v (ir_put r0) (ir_put r) M M'.
  Proof using C FP.
    intros s c r0 r R M HD0 HM HX RG Hm Ep Eo Er Ei HF HV H1 H27 Hput Hnx.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    (* ---- &head's shadow (frame 504), s6 := left, head = 0, `jal crc32` ---- *)
    pose proof (isl_head _ _ _ _ _ _ _ (la_sc _ _ _ HM)) as C48. cbn [iset_head is_head w_s] in C48. rewrite HD0 in C48.
    assert (C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia; exact H1).
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    assert (WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ihc_tail0 M R FA S ZP) as W. iaA_feed W. specialize (W (ir_left r)). iaA_feed W.
    destruct W as (R2 & MS2 & B1 & B10 & B11 & B12 & B21 & Fr2).
    destruct (hcrc_crcR s c r0 r R R2 _ HM HX RG Hm Ep Eo Er Ei HF HV H27
                ltac:(intros q Hq; apply Fr2; eapply reg_in_sub; [| exact Hq]; reflexivity) B1 B11 B21 Hput Hnx)
      as (R5 & M5 & MS5 & HE5 & MF5).
    exists R5, M5. split; [eapply mstepsF_trans; [exact MS2 | exact MS5]|].
    split; [exact HE5|].
    rewrite <- Ep. exact MF5.
  Qed.

  (** wrap's low byte and check's low half, read from the state's 4- and 8-byte cells *)
  Lemma cell_lo : forall (M : word -> option byte) a n k x, cell s6a_segs M a n x -> (k <= n)%nat ->
    cell s6a_segs M a k (x mod 2 ^ (8 * Z.of_nat k)).
  Proof using.
    intros M a n k x H Hk.
    assert (H' : cell s6a_segs M a k x).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M n (zw a) _ k H) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    apply (cell_mod s6a_segs M a k x _ H'). apply Z.mod_mod. apply Z.pow_nonzero; lia.
  Qed.

  (** the mismatch: next to frame 496, msg := "header crc mismatch", mode := BAD, BAD's arm *)
  Lemma hcrc_badR : forall (fl : Z) (s : inflate_state) (c : icall) (r r1 : iregs) (R : bvmap 5 word)
                           (M : word -> option byte),
    LMEMA v (mkW s c r) M -> LXA v (mkW s c r) -> is_mode s = HCRC -> 0 <= is_check s < 2 ^ 64 ->
    hce v fl (mkW s c r1) R ->
    ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_in r1 = ir_in r ->
    Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw ihc_E2) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
      /\ ENTRYA v (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1) R' M'
      /\ MFRAMEA v (ir_put r) (ir_put r1) M M'.
  Proof using C FP.
    ltac2:(KReplay.run1z (kr_t_InflGzHcrcA4 ()) [] "#3asp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000S10g000Ng001ng003FS11Q11g004^g005JS12g005hS13g006MS14g0072S15O1O1S16O1S17g007WS18Q12Q14!s%4!sR&9O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@Q1?g008:Q!ss&!sU$AO1S1BO1S1CpB1!u/$Dg008\S1Ep,1vg00:2S1Ff5f4f3O3f0O3g00;GS1Gp,1vQ1Ff6f5f4O3O2g00<YS1HQ!us$=3S1If7O1g00>KS1J!s`$?`S1Kg00@;S1Lg00@WS1Mg00A5S1Nf8O1!sm$BNS1OQ!s7%g00BjS1Pg00CGS1Q!un/RQ1QQ!u`%SO2S1TO2!sf$Cep,1vf:Q1Ff9f8f6O3f5O4Q!tj'E:S1Uf7O1Q1U!tC$3!sA+FQS1Vf8O1Q1Vf9!sA0GhS1Wf9O1Q1Wf:!sA0I?S1Xf:O1Q1Xf;O1!ub$JUS1Y!sI+JnS1Zg00KLS1[f>O1!u2$!x$$\O2Q1MO3O1Q!sW-LdS1]f<O1Q1ZQ1Nf?!sY&3!s%O!vG&^O1S1_O1S1`O1S1aO1!s$5S1bO1S1cO2!tX%Kg00N<S1d!vj$<O2Q1K!tk$?g00OPS1ef<g00PQS1fQ17Q!wa&3!s+'!tI&gO1S1hO1S1i!x;$Q4S1jO3S1k!wq$QPS1lg00RTS1mg00S1S1np,1v!sS$TES1og00U]S1pQ1Ff@f?f=O3S1qO1S1rO1O2!wO%!ti&Q1ef<Q!t_,3Q!tJ%sO1S1tQ!tH%uO2Q!tC$W1S1vQ!sm$!sk?!|z%!}G$wO1S1xO1S1y!ss&z!ss$Q1]!snE!wY%!xa${O1S1|O1S1}!sn&~!tc'XIS20!ss$S2!svD4Q!xJ$22O1S23O1S24!sv%25!sv'YaS26!u[HgO1S27O1S28!sk&9!sk$fA!uMF6O1S2:O1S2;O1S2<!sh&=!v=&mg00[9S2>!xJ%!vv-4Q!tB%?O1S2@O1S2AO1S2BO2S2CO1S2D!tJ$g00\MS2E!#3}$qO2Q1L!sl$!t=$FQ21O2!s$3g00]aS2GQ1@Q1@Q2GQ1D!s%$Kg00^;S2Hg00_CS2Ip,3RNGg00`WS2Jp,2fxf?!v^%aXS2KO1f>g00c0S2LO5Q!sI'1!sI%dCS2Mg00eYS2N!{]$2Of0Q2LO5S2PO4!t?%fmS2Q!#64%g00hBS2RfCQ2N!tw$i\S2SfBg00k6S2TO2f@O3f1f0O4g00lXS2U!sb%UfA!#4g$@O1f>f0O5O2O2i202M'pB0120O2i212R!s4%1O2f6Q!}|&>!}|-Q1ef?Q1k!wg'Q!}-'Q1oQ!||%CfBf@O3S2VO1S2W!||8?Q!|^&Q1vQ!sJ$!sH6!|3,!sH;!{e%Q20!sH$S2X!sK6!{:&Q26!sm;!zo'D!sB7=O2Q!yc&Q!y^&2V!y^%2FQ2X!yV5!sh0@!vJADfCfAO3S2YO1S2Z!vJ8@!vJ0Z!u96@!vJ0!sH:!vJ-ZO1S2[!sK6!vJ/!sm9!vJ'E!sB7!vJ7Y!vJ,[!vH4!|s7Q2HQ!|i'!|A+C!td$KO1fB!|/$Q!|/&Q!|&+Q2RfG!{}$Q2SfFQ!{s$D!{s'Q!{n,E!{n%DO1fB!{n'!{h'!{b+0!uN,B!x0AFfEfCO3!vK$!x&5C!x&/!sW%GfFfDO3S2\O1S2]!w+6C!x=0!sH:!x=-]O1S2^!sK6!x=/!sm9!x='H!sB7!x=7\!x=,^!{_@D!up5HfGfEO3S2_O1S2`!t_6D!up0!sH:!up-`O1S2a!sK6!up/!sm9!up'I!sB7!up7_!up,a!{,[G!{,+F!{,>K!{,+J!{,%H!{,6I!{,%HO1fF!{,GF!wV5JfIfG!zy&!u{3G!wP/!sU%KfJfHO3S2bO1S2c!s[9!wc-cO1S2d!sK6!wc/!sm9!wc'L!sB7!wc7b!wc,d!zS>H!uL5LfKfIO3S2eO1S2f!t]6H!uL0fO1S2g!sK6!uL/!sm9!uL'M!sB7!uL7e!uL,g!z/YK!z/+J!z/>O!z/+N!z/%L!z/6M!z/%LO1fJ!z/GJ!w25NfMfK!z/:K!w+/!sU%OfNfLO3S2hO1S2iO1S2j!s^6!w?/i!t$8!w?'P!sB7!w?7h!w?,j!yc<L!u$5PfOfMO3S2kO1S2lO1S2m!tB4L!u$0l!u$6L!u$+Q!sB7!u$7k!u$,m!y?WO!y?+N!y?>S!y?+R!y?%P!y?6Q!y?%PO1fN!y?GN!vf5RfQfO!y?:O!v]/!sU%SfRfPO3S2nO1S2o!s[9!vp&T!sB7!vp7n!vp,0Q!s{$!xu9P!t^5TfSfQO3S2pO1S2q!t^6P!t^+U!sB7!t^7p!t^0q!t^,!xSMS!xS+R!xS>W!xS+V!xS%T!xS6U!xS%TO1fR!xSGR!vD5VfUfS!xS:S!v>+X!sB7!v>61FfWfVfTO3S2r!vI/1pQ2!#Q}$!x+7T!t7+Y!t74T!t7;XfWfUO3S2s!t73s!t7,!w]MW!w]+V!w]>[!w]+Z!w]%X!w]6Y!w]%XO1fV!w]GV!uu+!#J,4W!uu;[fZfXO3S2t!uu3t!uu-!sq/X!sq;\f[fYO3S2u!sq3u!sq'!vfM[!vf+Z!vf>_!vf+^!vf%\!vf6]!vf%\O1fZ!vfGZ!uW;_f^f\O3S2v!uW3v!uW+!sW0`f_f]O3S2w!sW3w!sW%!v-M_!v-+^!v->c!v-+b!v-%`!v-6a!v-%`O1f^!v->!u=,bfaf_O3!u:21Ffcfbf`!#MF&fQ!#Vb&`!yH2a!#[q&R!#[Y%x!ze$g00mnS2yp,1!v^$S2z!zt2a!#\R,:O1S2{!sg&|!sg'oCS2}!sg,~!sg>{O1!sd%30!sd&10WQ!sd-3!s'$2!si>4!sl$S33!sq+4!sq$Q!#]k&O1S35!sg>3Q1wO1S36!sg+7!tZ'1lS38!}n4!sc127O1S39!sc+:!sc'38S3;!tQ,<!sl=2?O1S3=!sg&>!sg'4LS3?Q!sj/@O1S3A!t]>5!tU+B!u{%1mg015^S3C!sl%Q2{O2S3DO1S3E!vtA_O1S3FO1S3G!sz&H!sz%3?Q!sg%IO1S3J!sl>`O1S3K!sd&L!t`'Q!t[+!#bM+s!uW%MO1O2S3NO1S3O!tm@22O1S3PO1S3Q!t/&R!t/53QO2S3SO1S3T!su>^O1S3U!sm&V!tv;!t<%WO1S3XO2S3YO1S3Z!ypA!#k5$3[!t&&\O2Q1eg0171S3]!ts'\O2S3^!so;\!sb&_!sb$Q!s],_O2S3`O3!tK9w!xy+a!yg'8ES3b!yd,cO3O2!s$;!#5\Ld!#5\'c!#5\=h!#5\'g!#5\$e!#5\5f!#5\$eO1fc!#8dFcQ2xO2Q!#4R3dQ2|O2Q!#4%3dQ30O2Q!#3V3dQ34O2Q!#3,3dQ!~j&Q!~e6dQ!~J$!~74dQ!}y$!}^4dQ!}K$!},4dQ!|g$!|W4dQ!|A$!{n4dQ!{P$!{74dQ!zy$!zP4d!yw$Q!yw4d!yX$Q!yX1dQ!yE$!y2B!sm/e!w2:e!w2:e!w2:e!w2?e!w2:e!w2:e!w2:e!w2:e!w2:e!w2:e!w2:e!w2:e!w27e!w2E!}<Mh!}<+g!}<>l!}<+k!}<%i!}<6j!}<%iO1fg!}<Gg!xp:h!xp:h!xp:h!xp?h!xp:h!xp:h!xp:h!xp:h!xp:h!xp:h!xp:h!xp:h!xp7h!xpF!sk/i!vp:i!vp:i!vp?i!vp:i!vp:i!vp:i!vp:i!vp:i!vp:i!vp:i!vp:i!vp7i!vpC!|`Ml!|`+k!|`>p!|`+o!|`%m!|`6n!|`%mO1fk!|`Gk!xV:l!xV:l!xV?l!xV:l!xV:l!xV:l!xV:l!xV:l!xV:l!xV:l!xV:l!xV7l!xVD!si/m!vV:m!vV?m!vV:m!vV:m!vV:m!vV:m!vV:m!vV:m!vV:m!vV:m!vV7m!vVA!|+Mp!|++o!|+>t!|++s!|+%q!|+6r!|+%qO1fo!|+Go!x<:p!x<?p!x<:p!x<:p!x<:p!x<:p!x<:p!x<:p!x<:p!x<:p!x<7p!x<B!sg/q!v<?q!v<:q!v<:q!v<:q!v<:q!v<:q!v<:q!v<:q!v<:q!v<7q!v<?!{PMt!{P+s!{P>x!{P+w!{P%u!{P6v!{P%uO1fs!{PGs!wz?t!wz:t!wz:t!wz:t!wz:t!wz:t!wz:t!wz:t!wz:t!wz7t!wz@!se/u!uu:u!uu:u!uu:u!uu:u!uu:u!uu:u!uu:u!uu:u!uu7u!uu=!zoMx!zo+w!zo>|!zo+{!zo%y!zo6z!zo%yO1fw!zoGw!w[:x!w[:x!w[:x!w[:x!w[:x!w[:x!w[:x!w[:x!w[7x!w[>!sc/y!u[:y!u[:y!u[:y!u[:y!u[:y!u[:y!u[:y!u[7y!u[;!z6M|!z6+{!z6=p+01A!z9'p+01@!z<%}!z<6~!z<%}O1f{!z<G{!wG:|!wG:|!wG:|!wG:|!wG:|!wG:|!wG:|!wG7|!wG<!sa/}!uA:}!uA:}!uA:}!uA:}!uA:}!uA:}!uA7}!uA9!y`L!y:%!yc&!y:&!yf?E!yf/D!yf$p+01B!yi5p+01C!yl$!sG%!t+%!yrF!tT%!wB8!t|%!wE8!sA&!wH7!sA&!wK7!sA&!wN7!sA&!wQ7!sA&!wT4!s>&!wW8!se2B!u<=B!u<=B!u<=B!u<=B!u<=B!u<:B!u<7!ykPE!yk/D!ykAI!yk/H!yk+F!yk9G!yk+F!t+&!ykJD!w:=E!w:=E!w:=E!w:=E!w:=E!w::E!w:8!sc2F!tw=F!tw=F!tw=F!tw=F!tw:F!tw5!y1PI!y1/H!y1AM!y1/L!y1+J!y19K!y1+J!t+&!y1JH!vu=I!vu=I!vu=I!vu=I!vu:I!vu6!sa2J!tZ=J!tZ=J!tZ=J!tZ:J!tZ3!xOPM!xO/L!xOAQ!xO/P!xO+N!xO9O!xO+N!t+&!xOJL!vX=M!vX=M!vX=M!vX:M!vX4!s_2N!t==N!t==N!t=:N!t=1!wmPQ!wm/P!wmAU!wm/T!wm+R!wm9S!wm+R!t+&!wmJP!v;=Q!v;=Q!v;:Q!v;2!s]2R!sx=R!sx:R!sx/!w3PU!w3/T!w3AY!w3/X!w3+V!w39W!w3+V!t+&!w3JT!uv=U!uv:U!uv0!s[2V!s[:V!s[,!vQPY!vQ/X!vQA]!vQ/\!vQ+Z!vQ9[!vQ+Z!t+&!vQJX!uY:Y!uY,fj!$8I+p+01^!tm$!tD%!vS'LQ1M!$^u'p+01_!sP+\O3O1S3dO1S3e!sU0vQ!s<%f!w@,0Q1mQ3eQ3fO2g019YS3gp!$,K$!xA%!sc'20!sc&hO2Q1OQ3hQ1S!{z+!t1+]!sL&i!sL&iQ1PQ1RQ3h!#4z,!sz+6!sT&jO2Q1LQ3jg01:mS3k!tQ&!t,4U!sW&l!sW&lQ!sR10!sR+f0O2S3mQ1Of0Q!uJ+2O2S3n!sK+g01<AS3oQ10g01=SS3pg01>lS3q!vu&ap+01`!vz$O3S3rO1O1f1O3S3s!uX&s!$5/,=O1S3tO1S3uO1S3v!x~%1000i221ipB112!#Bw'!#6lS^!{4/]!{4Ab!{4/a!{4+_!{49`!{4+_!t+&!{4?!z:-!v/%!y{2!zR+b!v`+_!zR%wO1S3x!z<21oQ3wO1Q!s?$!z<>!sc$y!w<&y!z<;!sL$z!sL&z!z<'y!z<:!sT${!yc&{Q!z7@!sR$|!sR&|!z74!ym-Q!yh$Q3pQ!y^+dp+01c!v-$!$C5$!y[%}!tw&}Q!yC/!y>6!v~8c!w'+`!v~%~O1S40!v~6~O1Q!s?$!v~>!sc$!x:$OQ41!v~;!sL$2!sL&2!v~&41!v~:!sT$!$F6%43!v~A!sR$4!sR&4!v~Re!w'+bO3S45!w%+46!tz&6!w%@!}?Pb!}?/a!}?Af!}?/e!}?+c!}?9d!}?+c!t+&!}?E!y#$!uh%!xh5!yB+f!vD+c!yB$47O1Q1vQ47!s]$!y-=47O1S48!vd&8!y-:!sL%9!sL&9!y-'8!y-9!sT%:!xZ&:!y-@!sR%;!sR&;!y-Rhp+01g!ur$!}--4<!tw&<!y'A!vk;g!vp+d!vk%=!vk&=!vkC=O1S4>!tL&>!vk;!sL$?!sL&?!vk'>!vk:!sT$@!v?&@!vkA!sR$A!sR&A!vkRi!vp+fO3S4B!vn,C!tz&C!vn>!|qPf!|q/e!|qAj!|q/i!|q+g!|q9h!|q+g!t+&!#C@A!xl-4BO1S4D!x[&D!x[B!yE+j!v[+g!yE%EO1S4F!vR&F!xt;!sL$G!sL&G!xt'F!xt:!sT$H!xH&H!xtA!sR$I!sR&I!xtRlp+01k!uI$!|a/J!tw&J!xq?!v@;k!vE+h!v@%KO1S4L!sy&L!v@;!sL$M!sL&M!v@'L!v@:!sT$N!ul&N!v@A!sR$O!sR&O!v@Rm!vE+jO3S4P!vC,Q!tz&Q!vC<!|4Pj!|4/i!|4An!|4/m!|4+k!|49l!|4+k!t+&!|4?!xA1!ug%S4R!uc&R!x,:!xl+n!vS+k!xl%SO1S4T!se&T!xF&20Q4SO!#?P9!sY%U!ww&U!xKA!sR$V!sR&V!xKQ20p+01o!u$$!{e/W!t|&W!xH=!uu;o!uz+l!uu%XO1S4Y!sw&Y!uu-X!uu<!sY$Z!uI&Z!uuA!sR$[!sR&[!uuR1!uz+nO3S4\!ux,]!u#&]!ux:!{@Pn!{@/m!{@@22!{@-21!{@+o!{@820!{@+o!t+&!{@G!wv%4\O1S4^O1S4_!ud&_!we-^!we;!xY'22!va'1o!xY%`O1S4a!wR&a!w~A!sR$!%&z%4b!w~R4p+023!tM$!zu/c!u=&c!w{;!u@;3!uE+0!u@%dO1S4!%&B%4e!u@A!sR$f!sR&f!u@R5!uE+2O3S4g!uC,!#WA%4h!uC8!z>O22!z>-21!z>A6!z>/5!z>'23!z>94!z>'23!t+&!#6XG!wA$!uc%S4i!vY&i!w,@!wr+6!vU+3!xj%S4!#Yh%4j!wCR8p+027!sv$!y]/k!w@&k!w@9!tg;7!tl+4!tg'!#Zx%4l!tgR9!tl+6O3S4m!tj,n!tj&n!tj6!y&P6!y&/5!y&A:!y&/9!y&+7!y&98!y&+7!t+&!#4BG!vh$!ua%S4o!vW&o!vWR<p+02;!tu$!x@/p!vT&p!vT6g01@@p,1vp,1C!xM,O!t/$!#V@%31!#5o%!$pG%3O1S4qO1S4rO2S4sO2S4tO2S4u!sb$!%Y#$1AVS4v!sb$QQ1<O1S4wO2S4xQ1MO3S4y!u?'m!sJ'!%_31xO1S4zO1S4{O1S4|O1S4}!v>%~O2S50!$su+2S51!u01!$lo%!u6&!$l}'!u</;O1S52O1S53O2S54O2S55O2S56!u<+Q4v!sc,2FO2S57!u5%58!u5-!$o|4!%Yo'!s%$3WO1S59O1S5:O1S5!tH$<O!%'e$1S5=O2S5>Q!tQ%?Q1Kg01B6S5@Q1LQ5>!wN&LQ50!uO-O2S5A!sR&PS5BQ31Q!v7%CQ1KQ5B!tf,!t/%D!v@0!$vc'!v@$!%U^'!tR%EO2S5F!u}0!sH+2{O2S5G!u}&H!u},!%VJ-!uc%IO2S5J!sz&!tJ$!uI&J!wg0!uZ$!t^,O2S5L!sS1!uv,!sM1M!u`&!u5,!tA$N!u],!%Ju&O2S5O!tz,!%K4'!#gt+!tu&P!vD'LQ1\!sE/1O!s4+!#bh&KO2S5Q!tY%RQ5B!s}7S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5cO2S5d!}a%4uQ5d!#5OO;!#5O-:!#5O@?!#5O->!#5O'<!#5O8=!#5O'<!t+&!#5O=!u/%1KQ4yQ5c!u8P?!u8/>!u8AC!u8/B!u8+@!u89A!u8+@!t+&!u8?!u/$1KQ51Q5b!u8PC!u8/B!u8AG!u8/F!u8+D!u89E!u8+D!t+&!u8>!u/%1KQ56Q5a!u8PG!u8/F!u8AK!u8/J!u8+H!u89I!u8+H!t+&!u8?!u/$1KQ58Q5`!u8PK!u8/J!u8AO!u8/N!u8+L!u89M!u8+L!t+&!u8?!u/$1KQ5?Q5_!u8PO!u8/N!u8AS!u8/R!u8+P!u89Q!u8+P!t+&!u8?!u/$1KQ5AQ5^!u8PS!u8/R!u8AW!u8/V!u8+T!u89U!u8+T!t+&!u8?!u/$1KQ5CQ5]!u8PW!u8/V!u8A[!u8/Z!u8+X!u89Y!u8+X!t+&!u8?!u/$1KQ5DQ5\!u8P[!u8/Z!u8A_!u8/^!u8+\!u89]!u8+\!t+&!u8?!u/$1KQ5FQ5[!u8P_!u8/^!u8Ac!u8/b!u8+`!u89a!u8+`!t+&!u8?!u/$1KQ5HQ5Z!u8Pc!u8/b!u8Ag!u8/f!u8+d!u89e!u8+d!t+&!u8?!u/$1KQ5KQ5Y!u8Pg!u8/f!u8Ak!u8/j!u8+h!u89i!u8+h!t+&!u8?!u/$1KQ5LQ5X!u8Pk!u8/j!u8Ao!u8/n!u8+l!u89m!u8+l!t+&!u8?!u/$1KQ5MQ5W!u8Po!u8/n!u8@33!u8-32!u8'30!u8831!u8'30!t+&!u8?!u/$1KQ5NQ5V!u8O33!u8-32!u8A7!u8/6!u8+4!u895!u8+4!t+&!u8?!u/$1KQ5OQ5U!u8P7!u8/6!u8A;!u8/:!u8+8!u899!u8+8!t+&!u8?!u/$1KQ5PQ5T!u8P!#J>-3!#J>@3!#J>-3!#J>'3!#J>83!#J>'3!#J>$3!#J>>!u/%1KQ5RQ5S!u8P!#J>-3!#J>@3!#J>-3!#J>'3!#J>83!#J>'3!#J>$3!#J>>!u/$g01Cap!#YT0O!$9c$E5S5ep!#P4'f!sB'mQ!s='!#[C,!#W`,aO1S5gO2S5hO2S5iQ1!#[V'!sU-!#u=+Q!#QX&jO2S5k!tS%5fQ5k!vtPD!vt/C!vtAH!vt/G!vt+E!vt9F!vt+E!t+&!vt?!u/$1KQ5iQ5j!u8PH!u8/G!u8AL!u8/K!u8+I!u89J!u8+I!t+&!u8?iQ5jg01FI!y-%3RNGp,2FP!y9$4g01G_S5l!u6&!#Zs$3g01Ha!sV2O3Q!sM,!#[1,3g01J7!t'8!sW,1mg01KNS5m!#^\23[O2S5nO2S5o!#_}6!s%Ab!#]l&!s$;S5pO2Q1QQ5<O1!tz$Kk!uO>!#Zx-3g01MA!uODQ5!#\z,!u?%qQ!tD'22O1S5r!sr$NX!xc&p+03!xe$Qp+03PO3p+03M!xv$!wW$Ol!tC$+03M!|M$g01Q@S5sQ2Ip+03N!wE0!yf$!sB-!u8/4!~_+!#[h/tg01RMS5u!s[&O!#\754!#f3$!sg-!~L+S5vQ!sb-!#3E4!sb3g01SYS5w!sg,x!sg-g01TmS5!%[P%Q!sM+!sl-!uU,g01VAS5z!y@03u!x\,{!v/3g01WYS5|Q1QQ3tO1S5}!sI&u!sI-Y2S5~!s{'|O1S60O1S61!sQ$g01ZIS62!wF,@g01[IS63!wv$\bS64!wG,!u@&g01^2S65O4O2!s$1!#3MOR!#3M-Q!#3M@V!#3M-U!#3M'S!#3M8T!#3M'S!t+&!#3M>!vo'P!z<>Q!z<55t!w/,R!y~A!ym/R!ymA!yW/RQ!yRIQQ5zQ!y64QQ5|Q!y%4QQ5~Q!xl&Q!xg+QQ3@Q63O4Q!x]+Q!x]+Q!xX8!t9/R!v<AS!v<MS!v<MS!v<JR!v<8R!v<8R!v<8R!v<5R!v<?!{lPV!{l/U!{lAZ!{l/Y!{l+W!{l9X!{l+W!t+&!{lGT!x:AV!x:MV!x:MV!x:JU!x:8U!x:8U!x:8U!x:5U!x:?!v1%!&U''p+03[p+03Zp+03Y!$\$&5@!s%&!$@i%!sI$\O!#tw$6O1S66!$]0%!sC35O1!$`B-!sE0MO3S67Q1LQ2{g01_HS68!sC&O2S69!z&$!tC7RO3!s>73[!s>91Q!&LQ$6:!ts63U!$jP&S6;!tw&!#sX$!u$'!tc+!u$$!t/-I!s>&g01`aS6<!t+,!s@'Q2NO3O2S6=!t$%69Q1L!sw-2<!|`&!s{+!y5'!v<&>Q!#I'%!%l$%!v?-!sW4PQ1R!sG/!$lx,g01b6S6?!th,O1!u]'!#|s%cOS6@!u_4!uz+@!ub,dhS6A!xH&S6B!uN$=!up'Vp+03ZO1Q26!s0&!$i{%!st%6BQ67!v&&;!uR%g01eFQ5QO1S6C!t7,!#Kb$!ta,!#Kc$!s$'!yf-X!t@'!$Gz66CQ1W!tW'!sx$!s5+!sx&!sR-!uK%g01ecS6Dp+03[!s\%LQ!s5+Q1t!s\'!v[-g:S6E!v[0!vU&!s;,!{r0g01hVS6F!yZ0ikS6Gp!xM2!sG/kCS6H!{I5]!{y:]!{y:]O1Q!{q4]!{q0!#4I$!w7/O!#8FR!#gU-3!#gU@3!#gU-3!#gU'3!#gU83!#gU'3!#gU$3!#gU?!#4h6^O1Q!#4`3^!#4`@^!xH+LQ2{!|v&!$=R+!t06!wZ7^!wZ:^!wZ7^!wZ0!#4J=_!#4J9_O1Q!#4E3_!#4E,I!s{&!uI-_!{Y+!t%+!#4T-!#4@9_!#4@B_!#4@1Q!#4;'_!#4;2!~S&_!#46<!uN$!#41+J!sv$I!u\'Vp!y;&!#41$]!#412J!w'0!t5'!~21!sC/!x56_!x5:_!x57_!x50!#3s&C!uB,!#5A-_!#5AC]!#5AB]!#5A0]!#5A<!#5,%^!#5<0^!#5<7!#4z%_!#576_!|I5!#52'!v1$Gp!y:2!sB-!#5$5`!w=:`!w=:`!w=7`!#=s1K!#5'9!|c;`!|c:`!|c7`!|c-L!|c5`!|c1`!|cI`!|cC`!|c<`!|c:`!|c=`!|c1M!sv$L!u\'!|c$^!|c+^!|c3M!x/5!|c+6!za-!t:+!{[/`!{[D^!{[C^!{[1^!{[D_!{[1_!{[?`!{[7`!{[>`!{[+`!{[4`!{[:a!{[:a!{[:a!{[7a!#=]C!#=[O!#{x-3!#{x@3!#{x-3!#{x'3!#{x83!#{x'3!#{x$3!#{x>!}V8b!}V:b!}V7b!}V+!}S5b!}S1b!}SIb!}SCb!}S<c!}S:c!}S=c!}S1N!sd0!s|+!un5c!un+!s='V!wD'!~#%a!~#3N!yf0cO!#;d=c!zp:c!zp:c!zp7c!#;d?c!#3/0c!#3/Ca!#3/Ba!#3/0a!#3/Cb!#3/0b!#3/>c!#3/6c!#3/=c!#3/'c!#3/3c!#3/9d!w=:d!w=:d!w=7d!#;d1O!#327!zt/d!zt:d!zt=d!zt1P!zt6d!zt7d!zt9b!zt+b!zt3P!v@5!#9u+O!yl3d!yl1d!ylDb!ylCb!yl1b!ylDc!yl1c!yl?d!yl7d!yl>d!yl+d!yl4d!yl:e!yl:e!yl:e!yl7e!#9uA!#9sO!$4[-3!$4[@3!$4[-3!$4['3!$4[83!$4['3!$4[$3!$4[>!{g+f!{g:g!{g=g!{g1Q!{g6g!{g7g!{g9e!{g+e!{g3Q!wN0g!#7]>g!xX:g!xX:g!xX7g!#7]?g!|o1g!|oDe!|oCe!|o1e!|oDf!|o1f!|o?g!|o7g!|o>g!|o+g!|o4g!|o:h!w=:h!w=:h!w=7h!#7]1R!|r6!z`5h!z`=h!z`1S!z`6h!z`7h!z`9f!z`+f!z`3S!v+5!#7I+R!yX3h!yX1h!yXDf!yXCf!yX1f!yXDg!yX1g!yX?h!yX7h!yX>h!yX+h!yX4h!yX:i!yX:i!yX:i!yX7i!#7I?!#7GO!$Bj-3!$Bj@3!$Bj-3!$Bj'3!$Bj83!$Bj'3!$Bj$3!$Bj?!{S1j!{S=j!{S1T!{S6j!{S7j!{S9h!{S+h!{S3T!w:0j!#75>j!xD:j!xD:j!xD7j!#75?j!|[1j!|[Di!|[Ci!|[1i!|[Dj!|[1j!|[?k!|[7k!|[>k!|[+k!|[4k!|[:l!w=:l!w=:l!w=7l!|[A!vt2j!vtCj!vt1j!vtDk!vt1k!vt?l!vt7l!vt>l!vt+l!vt4l!vt:m!vt:m!vt:m!vt7m!vt>!#4OO!$N%-3!$N%@3!$N%-3!$N%'3!$N%83!$N%'3!$N%$3!$N%>!xr/l!xrCm!xr1m!xrDn!xr1n!xr?o!xr7o!xr>o!xr+o!xr4o!xr940!xr9!s>$!xr6!s>$!xr3!sS%!xr;!vT5n!vT1n!vTDo!vT1o!vT>!uG%!vT2!s;%!vT9!uH%G!s0&!vT1!sB%!vT61!vT:1!vT:1!vT71!vT<!|FP!$U7-3!$U7@4!$U7-4!$U7'4!$U784!$U7'4!$U7$3n!#a,@!xR-!vj'O!s5,!xRA42!xR042!xR?3!xR73!xR>3!xR+3!xR43!xR:4!xR:4!xR:4!xR74!xR=!u~:3!u~13!u~?4!u~74!u~>4!u~+4!u~44!u~:5!u~:5!u~:5!u~75!u~:!{PO4!$[O-4!$[O@4!$[O-4!$[O'4!$[O8!uZ%U!u|&!t+$!{PE!w|05!w|15!w|?7!w|77!w|>7!w|+7!w|47!w|:8!w|:8!w|:8!w|78!w|:p-0!$/q$lYS6Ug01m9S6Vg01meS6Wg01nQS6X!sI%o:S6Y!s1&c!uf$!#IJ%2S6Zg020DS6[!sF$20mS6\g021LS6]O1O2O3Q!sB$Q6]O2S6^O3g021kS6_O2S6`Q6UQ6VQ!s/Rg022WS6aQ6V!w2$!s$-g0237S6b!sA$g023WS6cQ10f!t|$dg0245S6eQ10!sE$4SS6fg0257S6g!s;'5bS6hg026AS6iQ6ig026aS6jg027AS6kQ!sQ&Q6hQ!sG$Q6jQ!s=Pg027eS6l!sB:8IS6m!vo%94S6n!x=$5O2S6og029WS6pg02:>S6q!vy$6O2O4g02:aS6rO7Q!t#9Q!sz$Q6oQ6pQ!s`%!zm'2S6sO4Q6rO7O7S6tg02;AS6u!sm9!t+LMO2S6v!t#&S6wg02;eS6x!sf7f3O6S6yO7O7!vj<!tGLRO2S6z!tG&!sud3[O2!srk6:!sr-!tOLU!s[+!s$%S6{O7g02<IS6|Q6iO1Q!wsXvg02<kS6}Q6o!wm+~!tgCg02=RS70!tl&2{O2S71!to,8g02>9!si,jO2S72g02>[f0f2g02?MS73g02?gS74g02@GS75!#5m$!s6%gf0f2O2Q75O3dg02AS!yg%f1O3O4S76i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__p!s4%7!#5a$Q!$9p0f0!$9h,f0!#8#2!s=+MO3f!%Bb$!s`-!#7\/f0!#7T0f0!#7L,f0!#7D,!t%&L!u^%2S77Q1Of!%<G$O!%Bz-6!s+$7!%m4$!#|F&49!#9P$[!s2&fJO3i287__arith!u~$!%@&'M!#8m+O!#Cj$!#8|'!t<%g02B2p!$K''49!sE$!#:M$3S7!s0$4p+043O4g02CFQ2IQ5zQ5|!s@$!$Wa'g02D!$T=-!'9=&2S79g02E\S7:g02G6S7;Q78!sW$HJS7<!sN'!{N$I^S7=p+045!%B5/2FO2S7>Q6\!s%-]O1O1S7?O1S7@O1S7A!s='Q1[Q7:Q7;!uJ&:!uO,O3O1Q!tC,S7BO1S7Cg02K>!uP05!tL,79Q7Bf0!{U$LGS7Dg02M2S7E!t>+7!%kJ%!$$X&1\O2S7Fg02MLS7Gg02N1S7HQ10Q7Eg02NPS7IQ1Lg02O0S7J!u/,!sg&73Q!#7\/7KQ7AQ1\!s?'\O2O<Q!#;_%Q!#;L+ORS7L!}D&!#;B$!~BBsQ6}!#6K&!u'$M!#4c&72Q76!}+%!|x%!|o%Q7Ff0!yz%O4!wz$P0S7N!$R1$45Q!wl&]O1Q4vQ7C!$'A$g02Q2S7OQ2{Q7I!x,/PO2S7QO2S7RO2O5g02QOS7!~d$4v!x7$!x4';!x9,!%Pm%7TQ7RO2!vu$!tP'7!tP-f0O5i291z!~^$9f0Q7Tg02QkQ!s`$Q7D!|53;!w4%U!|8,;O1!t3$S7V!}m%!sC3!$,q$!uQ%!ww-WO2S7XO2S7Y!|s$RNQ7UQ7V!s+$Yg02S7!s1$UQ73p-0Q7UO2O3Q7G!wQ$0!t2$0f0i2:1x!u5$:!s9%!#>l$S]Q1Of1f0O2O1i2;1y!sJ$;!sP'!tl,!u;,!yP%!u],!ux$Xg02T;S7Z!tE'!s%/P!tQ$!sz'!s19P!sS&!t,$g02TaS7[!tv+UDS7\Q1P!ty&4O2i2<1m!sc$<i2=1n!s1$=Q1R!vd$!tr%!w5$]Q7QQ7WQ!ti87O!tiE7O!ti/Q!td'Q7\Q7O!t_,!tZ%!tU&2{!z`$!sW$!#;5$^Q7P!xF'g02UhQ!}~%!sr&IQ7I!tN;H!tH'If0O1!t8&:!~J5KO<OBOBO<O6g02VMS7_!$q}'7`!xe$M!v3&a!zl&3[!#7t%MQ5n!#9%,000S7b!{9'!sY$cg02W5S7dg02WQS7e!t&%f1O3pB0000i2>2Ha!tk$>S7fQ7cQ7d!si&5nO2S7g!#:1,>S7hQ!to%5gO2S7iQ!td+5g!td,h!td3j!t#&!tO%5g!tO,!tI'k!tI1!sh/!sF$l!tF'3O2S7m!tF-3!tF,4!tF3n!tF13!tF5o!tF14!tF3pg02X5S7qQ31Q4wO2S7r!wN'!#PY%1M!s?$!s1'x!tS3s!u1&4rO2S7t!u1,4r!u1+4s!s\3u!u104r!u15v!u10!sh0!sF$w!tF&7WO2!tC,7W!tC+7X!tC1!t@07W!t@3!t=0!sb012>g02XfS7x!$o5,!yU$y!vK'!%UH'S7zQ7g!w7'o!un3{Q7q!#8I/Gp+04!s0$EO3S7|!#8L$}!#8L%!t[%}!s1,!{^$~!v3'!#9<0Ip+04H!s{$O3O1S80!#8/%!u~3!}:%KO2S81!vY,3K!z%,Q!u-282!v\03K!wv483!z%1Q!wv284!tF&1SO2S85!tF,1S!tF+1T!tF36!tF01S!tF57!tF0!sh0!sF$8!y>'Q!y>0Q!y>,R!y>?Q!y>:7~!t5/Q7q!%\3189!t8&!%Zs+S8:!s:'{!x@+5G!ui3;Q7x!$~b18<Q8:!ym-q!sZ3=Q7q!#E&18>Q7z!t>'!s7$?!se'7!se3@!vB&20p+04N!#<1$!vI'!s;%O!#H4'!&$M&!s>%PO1!yw5!v_-!sL%Q!%f+$!|~<!sx/Q!sx212>p-0!#LP%!#DF1Q6d!#D<+f!#D<8!#Pc9~Q6yO7S8AQ!#Q5'!sg:!#X{Pt!t@<wQ!#V594O6!#V2${O7S8BQ!#RnB!#R<CQ70g02YWS8C!s7$zQ1AO3!#R<,O8!#G':!wc$6!s+$7i2?4__p!#=t$?!wK,1KQ3mf!{8$D!#Q&2!$cl-f!$cd8f!#bW$f3!#Q&0!#a`1f!#aX1f!#aP-f!#aH-O2S8E!#Q,+!s6$FQ1Of!%9P&!#Ou$!zc1!#Q;-!s+$?!#QA1T!#Pe0T!~7&!s5,fKfeO5!#JN$i2@7__sat48!s7$@i2A!s7&9!s7$Ai2B!s7%5!#K%$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&!wh%Ei2F!s7&!ws%Fi2G!s7&!tV%Gi2H!s7&!xI%Hi2I!s7&7!s7$Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7%6!tx%Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R!s7&!tx%Ri2S!s7&!tx%Si2T!s7&!tx%Ti2U!s7&!tx%Ui2V!s7%7!tx%Vi2W!s7&!tx%W!#k\$!#8A%!&0v%!#Mq%O2eO3O6!#Mu+6!#OG-7TO5Q!#T^$7!%om24zO1S8GO2S8H!#Tf/7AO1S8I!%2|%8JQ7?Q1N!#T^/<p!#OU'!#T^28KO1S8Lg02Z:!#T^/7!#T^/8Kf2O8Q7DQ7EQ7?Q8J!#9B%!{N%S8MQ7G!#I@%7EQ7IQ1LQ7!tZ%RQ7]Q8JQ2{Q7^!#Sl4Q!#SgPzQ6}Q!#^s'!#S\;8M!#S\-!#R,-8HQ7?Q4vQ8L!#Pz/7IQ7?!#8T$!#S?%[DQ1Np+04=O1Q2F!u/bv!#Up+!#;`$N!u:D?!u:+!#nZ'Z!ta-1cO2Q4v!s8/!#4$$!t,$O!#R^$S!s]0>!s]'10!+SP'Q1]!y;$O1f0O3O!#`k$9!#|@$!t++>O1Q8OO2S8Pf0O6!sc3;O1Q8PO3O1g02[g!#<F+<O1Q1S!vYd70Q!#he+!#Y@;a!vN'Q7`Q7bQ7fQ7hQ7iQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7rQ7sQ7tQ7uQ7vQ7wQ7q!|H$!|E'!#FT$p+04F!#Xo%8Q!u{$!~:&8Q!s1,!v9$R!s4&!vT$!sn,Jp!#GN'!sn%!sU$!#@M2yQ7{!#AH&!x/$SQ7aQ8?!#A5%!t0%T!#Ay0U!#A+0F!#F#4V!sH&8R!#@i-S8WQ81Q82Q83Q84Q85Q86Q87Q88Q89Q8;Q8<Q8=Q8>Q8@!v5%p+04S!u1&!#Av&!s;'O2Q!ur1p+04U!u^:_!#BS1S8X!#C}2R!#C}9S!#C}4S8Y!#D$5T!#D$4S8Z!#D';T!#D'4S8[!#D'sy!#AxE!#ar&SO2S8\!#As'!#B|+!#oaB}Q!s],!#BNG!#B='f1!&fM$!&D}&Lf!&]=$!#@I4!&Xl'!v]-!s2,p+02ZO!t>%!#@#%!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$VO5!u'$P!#4J/O2Q1TO2!#36_80O1S8]!~x0]!{y4!~m,K!~r,!~mC!}N0SQ8UQ8VQ!}r3!}f48XQ8YQ8ZQ8[!}r,V!}r7V!}r:X!tc8!#HZ$!s%+Q1!s%7!$#Q%WQ6X!s5$!$$R$\Q6\Q8J!#6C$^O2S8_!sG07@O2S8`Q6^O3S8aO3Q6_O2S8b!sv&!s/]!$$z6O3!#lQ,\NS8cQ10Q!s+%!$%'$2O2S8df7!s;&!#:M%!s6+!sK%5O2S8ef7!sE'O4O4O4f1Q!sv/!sg3!sa%6O2S8fO4S8gf3!sf,!t/+!t5/4O2!s^+7O2S8h!sO$!tC0!#4AC!#3=?!$%^$|O2S8iQ6}Q!#O#+>O3S8j!#|f'!#QjX!tJ>g02\lS8k!tU-sO2S8l!#5^%5IO2S8mO3S8nQ6}!sJ'4Q2:O1S8oO2S8p!#~UG!t2%8!#~X&4~O2S8qO3S8r!ui$l!#6j'S8s!u`vQ!u7/39O2S8t!u/Ot!v0'=O2S8uO3S8v!u/4w!u/D!$${WQ70!t6,S8x!#VQ:9O6S8y!y?xQ!ud&!x[J!xB%t!v9-z!v9~!t6'S8{!v9;:O6S8|!v9F!tT]!v9'S8}!tT;;O6S8~!tT]!s|9<O6S90!#@kF8i!#@`5!#4`U8N!~k-6O2S91!#4RJ!v~Y!t<,9!$3M,!v,9=O6S92!#C:M70Q!#6b'S93O8!s$5!#CO@i2X4__x!#^q$Xi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x!s^%[i2\4__x!#D7$\i2]4__x7!s4$]!#DK%B012?i2^4__p!sx%^i2_4__p!sx%_i2`4__p!sx%`!#>aG1Lf3!#BU$5@Q1LQ1mf7!#88$94f5!#@1%mf5Q4~O2f7O2O2S95!sS,8!sS$f7!sP+7Q5=O2f8!sP%!&JK$OQ1Mf9O2f:O2S97!sd,9!#6A$98f8!sg+8!#8^$99f9!sj%:!sj,!sf$;f!sZ$<Q1KQ9;f?O2S9=Q1KfAQ1Of7f:!#GY%Q2Ff:O!$3U,!sd$>fDO2Q1Of:!#n'3!s+V!#HU&X!s+$Y!s+$Z!s+$[!s+$\!s+$]!#bD-!s+$^!s+$_!s+$`f!$%H$!#Ct'!wU$!#DI%]!#N}%O2Q4tQ55Q5E!#m1+!#[\'!&Q9'!#Gs$U!#I{,UO1!t%/!sv'fHp+01Vp+01Zp!&x1%!&]{$>p+02Jp+02Wp+03dp+04OO!#J1$!#Ja~!#JaQi2a1!t#%a!v\$!#Y-&!v\$g02]OS9?p!$7b+@p+04?p+04>O3p+04;Q1!%lC&2AO1S9@O1O1S9AQ7>p+04:g02^dS9BQ1Hg02_>!|@%O2S9Cg02_^S9D!|S&2{!&OH/4wO2S9EO4S9FQ!sK+!t#$O4S9G!#iJ'9C!sE,2F!#bD/4wO2O4S9HQ9GO3S9I!sY63=!&Sf93!+KI$9!#IZ$9KO1!ss%L!ss&M!ss64w!&T[A36O1S9NO!%uD+!sz$O!sz&P!to7X!sz$;!uJ2Q!sY&R!sY61S!tU=4Q5;!tM3S!sr&T!sr7QQ4{O1S9U!&W-B3!uT$O1S9V!t/3W!t/&X!t/9!sm%8o!sd%YO1S9Z!vgC9O1S9[!t73\!t7&]!y37B!#hQ3|O1S9^!sa%_!sa&`!tr?1i!tr%aO1S9b!sv03=!sn%c!sn&d!sn65}!uM<33O1S9eO1S9f!t2%g!sv%h!sv&i!tf<9KO1S9jO1S9k!t-960O1S9lO1S9mO1S9n!t%%o!t%&p!t%69g!{~<3!+UW$1S9q!w>'r!sp&s!sp68G!sp09Z!sY%t!sY&u!tK7^!xm@!s%/sO1S9v!xt'S9w!y#1x!t4&y!v\92@O1S9z!to1U!sa%{!sa&|!to7n!to39l!tA'}!s^&~!tA99@O1!sc05}!s^$:0!s^%:1!z??!#3B$S:2O1S:3g02`>S:4g02`[S:5!sx&!$Tu$S:6!sx&7!yQ=YO1S:8!t`29k!sf%9!sf&:!t`?3F!t`%;O1S:<!yK<!#6F$O1S:=!vG&:>!t,&?!}$@4Q2!#4_%S:!vY3:<!sp%A!sp&B!sp<3MO1!sc2!t1+2!#j&$:C!tg'D!su&E!wP@[!s\%F!x=3I!sk%G!sk&H!wC=aO1S:I!te;13Q1|!up'J!tj'K!s}&L!s}95:O1S:MQ!#<9-9zO2S:NO4S:!#9_%:P!tc<:CO1S:QO1Q!ye'O4S:R!s^&S!s^=!xn$T!uC>!}Q2:U!sz&V!xmB1`!u{'W!t+59fO1S:X!sx%Y!sx&Z!sx63v!v208G!sY%[!sY&\!tSC3Q1!#;~'S:]!tX22BO2S:^O4S:!#9>%:!#9><9j!zJ'!#E[+=O2S:aO4S:b!sf&c!w1==!sf42{O2S:dO4S:e!sf&f!tN=q!{r49z!v,%g!sc&h!sc=m!sc$3?Q9E!y2%i!sZ&j!u#=J!sZ':d!sZ%k!sZ&l!sZ94}!sU&^!sU%m!sU&n!wlFx!y|+!si$!$8G'!so$!#;8%:p!tz=8!v;428O2S:qO4S:!#;-%:s!sf=2!sf$:4!$~k'!$SS$4S:!#;8%:u!u<?!#As&Q2CO4S:v!sZ&w!upE!#Av$!up,:a!uj%!#;I%:y!u&=@!sZ'!y&0bO2S:z!sk%!#;S%:|!tVB52!tQ+:zO4S:!#;T%:!#;T-!#5q%;0!t`=F!wL4:3!vd$;1!sc$!v,E2?!v,,S;2Q8HO4S;3!sdJ39!vk/DO4S;4!saKP!sa/SO4S;5!sa>5;O1Q3IO4S;6!t0G!#@{+Q6A!tD,1!#AQ'!s8%aO1S;7O1S;!{7$S;!uG&S;:O1S;;!xE$;<!t@A:Q!u;%NO4S;=!sRBT!sR%YO4S;>!u@G4q!u@'S;?Q2!t3$@!t3B]!t3%!+nv&4S;A!sXBI!sX%b!sX,B!sX;:X!z,+O4S;C!sN$g02b2S;D!$/n%!s$4S;EO2S;FO2S;GO2S;HO2S;IO2S;JO2S;KO2S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2S;RO2S;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2Q9BQ9IQ;p!s/$MQ;o!s/$PQ;n!s/$RQ;m!s/$TQ;l!s/$XQ;k!s/$]Q;j!s/$`Q;i!s/$dQ;h!s/$iQ;g!s/$pQ;f!s/$sQ;e!s/$uQ;d!s/$yQ;c!s/$|Q;b!s/$~Q;aQ9BQ:1Q;`!s/$7Q;_!s/$:Q;^!s/$?Q;]!s/$BQ;\!s/$EQ;[!s/$HQ;Z!s/$LQ;Y!s/$PQ;X!s/$SQ;W!s/$VQ;V!s/$ZQ;U!s/$\Q;T!s/$`Q;S!s/$cQ;R!s/$fQ;Q!s/$hQ;P!s/$jQ;O!s/$lQ;N!s/$nQ;M!s/$pQ;L!s/$sQ;K!s/$uQ;J!s/$wQ;I!s/$yQ;H!s/$|Q;G!s/$~Q;Fg02bOS;qQ;0Q;EQ73!#6@$O2!#xP2!s$mg02biS;r!#7R%6U!s/$F!s/'H!s/'L!s/'O!s/'Q!s/'S!s/'W!s/'\!s/'_!s/'c!s/'h!s/'o!s/'r!s/'t!s/'x!s/'{!s/'}!s/&:0!s/'6!s/'9!s/'>!s/'A!s/'D!s/'!uN':K!s/'!u<':R!s/'U!s/'Y!s/'[!s/'!u<':b!s/'e!s/'g!s/'i!s/'k!s/'m!s/'!u`':!u`':!u`':v!s/'!ui':!ui':!ui'!w[+;1!s/'3!s/'4!s/'5!s/'!v5';<!s/'=!s/'!v>';@!s/'!vG';B!s/'CQ6aQ9C!$#Y4!s$~!s$&S;sO3eQ!zH'g02c@S;t!#7H%3e!$@V-;Q1mQ31Q9AO2Q8JQ7>O5Q!#cC/A!#cH+!#cC$<Q;2Q8H!sd%9B!#8\&FQ;3!#8m/H!s7$S;!#C>-L!s:&v!s:-O!s:&!#C2-Q!s:&x!s:-S!s:&!#Bo-W!s:&z!s:-\!s:&{!s:-_!s:&!#Bf-c!s:&}!s:-h!s:&!#BU-o!s:%<!#BU-r!s:&!#Vs-t!s:&2!s:-x!s:&!v6/{!s:&4!s:-}!s:&5!s:,:0!s:&6!s:-6!s:&!#WA,:9!s:&8!s:->!s:&9!s:-A!s:&!#W=,:D!s:&;!s:-G!s:&<!s:-K!s:&=!s:-!w~&<>!s:-R!s:&!#WB,:U!s:&@!s:-Y!s:&A!s:-[!s:&!#W4,:!w~&<C!s:-b!s:&D!s:-e!s:&!#Vy,:g!s:&F!s:-i!s:&G!s:-k!s:&!#Vp,:m!s:&!#iq,:!xv'J!s:-!xv'K!s:-!xv'!#Vi,:v!s:&!#it,:!y2'N!s:-!y2'O!s:-!y2'!#V{-!wj'Q!s:,;1!s:&!#iQ,;3!s:&!#W#,;4!s:$!s7-5!s736!s73<!s73=!s73>!s73@!s73A!s73B!s73C!s7%!#Db8S<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<wO2S<xO2S<yO2S<zO2S<{O2S<|O2S<}O2S<~O2S=0O2S=1O2S=2!#Dh$;uQ=!s/%vQ=1!s/$wQ=0!s/$xQ<~!s/$yQ<}!s/$zQ<|!s/${Q<{!s/$|Q<z!s/$}Q<y!s/$~Q<xQ9BQ<0Q<w!s/$1Q<v!s/$2Q<u!s/$3Q<t!s/$4Q<s!s/$5Q<r!s/$6Q<q!s/$7Q<p!s/$8Q<o!s/$9Q<n!s/$:Q<m!s/$;Q<l!s/$<Q<k!s/$=Q<j!s/$>Q<i!s/$?Q<h!s/$@Q<g!s/$AQ<f!s/$BQ<e!s/$CQ<d!s/$DQ<c!s/$EQ<b!s/$FQ<a!s/$GQ<`!s/$HQ<_!s/$IQ<^!s/$JQ<]!s/$KQ<\!s/$LQ<[!s/$MQ<Z!s/$NQ<Y!s/$OQ<X!s/$PQ<W!s/$QQ<V!s/$RQ<UQ;qQ<SQ<T!#Du%;3!#Du~O!{j$r!}u'!#=a,;3Q!#=\9!#gf$1Q;2!#=\$8H!#=\2B!#=a+!#=\$=Q:MQ:N!sd%!#=\-:O!#=\1:OO3S=!s:/L!s:&!#:`-O!s:&!#:`,9Q!s:&!#:`,9S!s:&!#j{-W!s:&!#:`,9\!s:&!#:`,9_!s:&!#jw-c!s:&!#:`,9h!s:&!#:`,9o!s:&!#:`,9r!s:&!#:`,9t!s:&!#j|-x!s:&!#:`,9{!s:&!#:`,9}!s:&!#:`-0!s:&!#:`-6!s:&!#:`-9!s:&!#:`->!s:&!#:`-A!s:&!#:`-D!s:&!#:`-G!s:&!#:`-K!s:&!#:`-!w~'!#:`-R!s:$!s7-U!s73Y!s73[!s73_!s73b!s73e!s73g!s73i!s73k!s73m!s73o!s73r!s73t!s73v!s73x!s73{!s73}!s729G!s72;1!s733!s734!s735!s736!s73<!s73=!s73>!s73@!s73A!s73B!s73C!s7%!#ZY<!s$IS=LO2S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2S=YO2S=ZO2S=[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=d!#<6$=3Q=d!s/$4Q=c!s/$5Q=b!s/$6Q=a!s/$7Q=`!s/$8Q=_!s/$9Q=^!s/$:Q=]!s/$;Q=\!s/$<Q=[!s/$=Q=Z!s/$>Q=Y!s/$?Q=X!s/$@Q=W!s/$AQ=V!s/$BQ=U!s/$CQ=T!s/$DQ=S!s/$EQ=R!s/$FQ=Q!s/$GQ=P!s/$HQ=O!s/$IQ=N!s/$JQ=MQ;qQ=KQ=L!#:%%:O!#:%X!#9H%:O!#9W/:O!#9W:!$1d$1Q:M!#9W$:N!#9W2C!#9\+!#9W$>Q;?Q2!$gy$Q!#P5/@!|I0H!s7$S=e!s:-L!s:&!#qC-O!s:&g!s:-Q!s:&!#q--S!s:&!$+#-W!s:&!#pz-\!s:&k!s:-_!s:&!#pn-c!s:&m!s:-h!s:&!#pg-o!s:&o!s:-r!s:&!#pF-t!s:&q!s:-x!s:&r!s:-{!s:&!#pB-}!s:&t!s:,:0!s:&!#Sm,:6!s:&!#Sm,:9!s:&!#Sm,:>!s:&!#Sm,:A!s:&!#Sm,:D!s:&!#Sm,:G!s:&!#Sm,:K!s:&!#Sm,:!w~'!#Sm,:R!s:&!#Sm,:U!s:%>!#Sm,:Y!s:&!#Sm,:[!s:&!#Sm,:!w~&>!#7J-b!s:&!#@3,:e!s:&!#Sm-g!s:&!#Sm-i!s:&!#Sm-k!s:&!#Sm-m!s:&!#Sm-!xv&>!#Sm-!xv&>!#Sm-!xv&>!#Sm-v!s:&!#Sm-!y2&>!#Sm-!y2&>!#Sm-!y2&>!#@3-!wj&>!#@3,;1!s:&!#@3,;3!s:&!#@3,;4!s:&!#@3,;5!s:&!#@3,;!z&&>!#@3,;<!s:&!#@3,;=!s:&!#@3,;!z>&>!#@3,;@!s:&!#@3,;!zR%!s7-B!s73C!s7%!#:S&S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>pO2S>qO2S>rO2S>sO2S>tO2S>uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0!#;O%eQ?0!s/$fQ>~!s/$gQ>}!s/$hQ>|!s/$iQ>{!s/$jQ>z!s/$kQ>y!s/$lQ>x!s/$mQ>w!s/$nQ>v!s/$oQ>u!s/$pQ>t!s/$qQ>s!s/$rQ>r!s/$sQ>q!s/$tQ>p!s/$uQ>o!s/$vQ>n!s/$wQ>m!s/$xQ>l!s/$yQ>k!s/$zQ>j!s/${Q>i!s/$|Q>h!s/$}Q>g!s/$~Q>fQ9BQ>0Q>e!s/$1Q>d!s/$2Q>c!s/$3Q>b!s/$4Q>a!s/$5Q>`!s/$6Q>_!s/$7Q>^!s/$8Q>]!s/$9Q>\!s/$:Q>[!s/$;Q>Z!s/$<Q>Y!s/$=Q>X!s/$>Q>W!s/$?Q>V!s/$@Q>U!s/$AQ>T!s/$BQ>S!s/$CQ>R!s/$DQ>Q!s/$EQ>P!s/$FQ>O!s/$GQ>N!s/$HQ>M!s/$IQ>LQ;qQ>JQ>K!#QF&@!#QF~!s$5!#QE&@!#QT0@!#>{:>!#QT&?!#>{$2NO5Q1?!$R;&!'xt,:WO1O1S?1O2S?2g02dXS?3Q1>f0O2S?4!$wt$?4!s[0!#}@%?5!~Y&?6g02eB!#@&,!%E8$p+04D!#@&$!#Rg$f1!$}vhOp+04Np+04M!$}v%?7!$p2-?7!$q|=Qp+04P!sm$!sc'8!$r#r!$qs'Z!$qs6Z!$qs9\!$|gDXO!%Ac5YO!$|d8!-H8$!%AcB[!%AcM[O!y?$9!%Af6!$sbM!$sJ2AO2S?:!$sJ$?;!$sJ&?<!s^&!s/]!$sJ@!$rM?!s64hO4O4f2!sU'gf4!$r$-!$sC'!sX'3Q8e!$r?G!$c^U!$q,%o!$mp%?1O2O3S?=!$pw/!%^~%?>!$k?G?>Q7!t#55O2!%CO,!$m4w!$sH,3PO2S??Q8mO3S?@Q!%ps-!v/J8qO3S?AQ6}Q??!u/~0Q!tn&!w4%iO2S?B!tyN?BQ8uO3S?C!ty2S?D!$n$|!t6+S?EQ!$rNz!uI%!x#J!wq&B!wqM!us]!t3'S?FQ!$r0G!u/E!xm&3!|{+G!$o4~!%;T$!%ym'?HQ!$rqG!$qFK^O2S?I!$qF~!$qF-gO2S?J!t<'90!tA/!&%}Y}Q!#5D'S?K!#5GNg02fY!s=$GQ6oO3!%Qu1!$r4P!$r+$!$q|$!$qt$!$ql$!$qd$!$q\4!$qT$!$qL$!$q;E!#CK%f!#8G$S?Lf!#>=$f1!s<&!#Bv%Q5@Q1LQ94f!%e2&mf1!$qQ,Q96Q!$pn'98f4!sL+4!sL%!'E5$9<!s<&6!s<%8!$p4%OQ1Mf7O2f@!$pO'<O2S?M!$pR+!s6$Nf!'f+&Lf:f;O2S?OQ1Of;Q1mf:Q:4f<!$q<$O2!$pp~!$ppF!$pj-^O!$pj%!$pX=!#AK'!sZ-!+A?&Q!#Gm$IO2S?PQ3!$pR%\p!+{>&lp!+H#&Dp+02Hp+02Pp+03jp+04UO!$p$$8i2b8__sat48!%Q=$bi2c!s8&9!%Fs$ci2d!s8'!%Q?$di2e!s8'!%S:$ei2f!s8'!zp%fi2g!s8'!z|%gi2h!s8'!%S=$hi2i!s8'!{T%ii2j!s8'!%S?$ji2k!s8'!$rP$ki2l!s8'!u&%li2m!s8%50!u&%mi2n!s8'!u&%ni2o!s8'!u&%oi2p!s8'!u&%pi2q!s8'!u&%qi2r!s8'!u&%ri2s!s8'!u&%si2t!s8'!u&%ti2u!s8'!u&%ui2v!s8'!u&%vi2w!s8&1!u&%wi2x!s8'!u&%xO6i2y2H!%y&$!%y0%Q1?Q?!%M>'Cp+04Af1O1Q6|Q1BO1S?Q!%N'$!zr+;!#NZ+3DQ!#N3,:q!#Mv$Rg02g<p,1vQ7|p!#fu'!#Mej!#L{$p+04N!#M$&S!#Me/S!#Me=Rp!#Mj'!sc'T!#Me{[!#Me6[!#Me9]!#MeDY!#Me6!'Lw+MQ!#LY/!#MV8\!#MVM!'Tf$?U!#MV0!#8#%!%K62!#K/%df!%S<'O4S?V!#Jo~Q71O3S?W!#<9/!#JWU28!#JW9!tj9!#=BP!#G`%X!#=8,!#<~F!#<,42{O2S?Y!#<,12!+|K-Lf1f!}9$Z!%f`%mf!+O&$!ym0!#9m'f0Q?!'gk+fH!%L{/b!s+$c!s+$d!s+$e!s+$!&<@$g!s+$!&9'$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!&<j$q!s+$r!s+$s!s+$!&<s$u!s+$v!s+$w!s+$xO6!#4Z3R!#4Z/Bf1O1Q!#4R4g02hSS?[Q1?Q3JQ1?!sY$?f0Q!-C-$5mQ3D!%sF$?\Q5pO2S?]O1S?^O3i2z1b!t@$zQ?[!x@$]!wR$!,<W$lf0O1Q?^!|S$129Q73!tg$^O2Q3Ig02i1Q3DO1O6!,='$4!,YZ$p+02nO6!sl'!s@&!-B[$3GQ1jg02jMS?_!s7%O2dO3O2!t6$!#66Zx!uZ,`!~=&3DO2!%v&+?\!%WL1?aQ7qQ!#\P%!sK'8!#6N=S!#6S+!#6N&b!#6N{\!#6N6\!#6N9^!#6NDZ!#6N6[!#6N-U!#6NC]!#6NM]!#6N$c!#\~R!#6o%!%Qh<6\Q8^!wD%!'3#$!sI/8IO2S?eQ?;O3S?f!#]F'g!sx9?dO2Q!%R9+?h!#]7&!s/+g!s/4!sJ~!#^T:!#^dU9!s64!%Qc$9O2!#^k0!s+%e!sG+8O2S?iO4!#_&9!sK%3O2!t0+!s+&ff9!%S:,!sC+h!s=/!%Rve!#9`+iO3Q!%Rv/2!$lh$3!#S+I?H!#\j~Q10Q2;O2S?jO!#\jMj!#^e%k!#^eQ!#]1[?E!#WPH!#\\[!uvJ!uh&!#\\c?F!#WV1!#]Bs!uF+!%Jn0!{2\?>!#e:&3O2S?lO3Q6p!%NT+!t0`!#Zt$?!%U}'?m!sug>!tig!#]u$!#\T'S?n!#]m|!%Q@'S?o!%P0:>O6!#]}b!%X\$!#4O&?>O3S?!%XjH?p!%Q#/!#]p8!#]vji2{4__x8!s4${i2|4__x9!s4$|!s+$!#^:X!s%%!#I6$f5O!+m@$!#\z%1!%Pf-:!%P9$!%OP%99!%Ng%!sF+;!sF%:!#^2':!%PY$;!#Iq'O!#]X%f=!s^/<!sM+!so+4~O2f<!s^1=O2S?q!#^Y$KQ?qfBO!&nA'mf9!s~&3!#@a$!t0$!s0%;O2S?rQ!#_5$!/E%&!s@$>O2fH!s7-Q1mf=f>O2S?!,XA%?sQ!/TU$!#B?-!s+h!#_=N{!s+$|!s+$!#_IA`!#_IE3!'+{+Q1v!#Cz%!#D++!sp/o!s:+!+,v%p+01R!%Q0'^p!,TD&np+02:p+02Fp+02Rp+02gp+02kp+02op+03lp+04WO!%PO$!#N}~!#N}Qi2}!#\q&!#^c$}!y#/!/BX-p+0!,G0$S?t!y6&t!y6&!#LlY?`Q!#L<%T!#L</T!#L<=Tp!#LA'!%uIx!#L9']!#L96]!#L99_!#L9D[!#L96\!#L9-c!#L9C^!#L9M^!wr%u!#L93Q1!&#qV93!#;0B!&Dy-!#:#9~Q93!&B^L!#7\&Of0!%\D%KQ77f!#5n%!&@r'!#4Q6!&#G/!%YV&^O1Q?uO2!s5,fQp+02`O!tK%!}M~!}MS!s+$!}A/!u$$E!yD+!s5'!}7kb!}70b!}7>U!}<,O3S?v!}:~!#Ux+!}:0^!}::`!}:E\!}:7]!}:/u!}:D_!}:N!+&a$!#VJ5!}:Y!&NkD!&MTi!&zS&vO2!#Cc/!}lHB!&MD08DQ!&Ke$!}g'!,9^1!}g2!#=x$!&KS1!'fj+[!s5&!&KS-bO1fYfs!&KS&!s+$!}|~!}|^!t}$I!uC1IO1!v1&g02k0!{3&J!{3$!|B0!&@He!#Vu-1;!#Vu-!&D$;T!&@X&i2~6__sat!s6%~i30!s6%1pB2130O3!u_,!}J+!u=%O2S?w!#>r%w!}Z&!#tQ+:NQ!$C^0!#C;+!/`v%S?xg02kW!$CW,Mp+04Lp+04K!$CW$!&AY$!#tp[!#5a'!#5B-Wp+04Vp+04U!#di&y!#6#/y!#6#=Yp+04X!sm$!#@8C!#5p-!#60-!#5|Hb!#5|6b!#5|9d!#5|D`!#5|6!'wk+!#590bO!$CZFc!#63Mc!#634!#Nf%!{h3!#tj~!#t%'9z!$@[$z!#trb!{4$!#tr|mO3S?{!#7U,!#trX9zO2S?|!#tr1!}@'Q1KQ!#ti0IO!#ti=3Q1>fJO2!~1+fI!#tp~!#tpX!s+$}!#tv5x!#tv/H!#tv<ln!'F\'G!sQ$Q3!$1K->!#PL'3Lp+03D!%zG'2!#PL&!%ze$V!%zj&!}a$1J!#Pt0Ffffbf8f7f6!'G|$fnfmflfkfj!#Ni5!#9\%]!s2&!#9c%L!''C$!~i%L!~i&p+045p+03mf!s,$8f4f3f2f1f;f@f:f?f9f!}P$=f=O!,@\,!'IZ<!-HF-4!-HF&!sE%f0Q1lg02nKS?}O1g02obS?~Q!s%$!sU%1lQ?2O1S@0g030dS@1Q8J!uY6!%eq$2O3Q1lQ:NO1S@2Q!sS&!%Up-!%Uy,!s+,!%dH$eO1!s$;S@3O2S@4O3Q3EQ@1Q7A!s}$3!sw6;7!sX%5!sa'6!s/'7O2S@8O3!uz$O4Q18Q17O1S@9Q!';0%31aS@:f0Q6UQ@9!/D-,:O1S@;Q1jQ!#yh$@;O2dO3!sN028!sF,28!sF51Q!0&3$@<!sn-<!sN55r!sF,5r!sF&aQ@9O1S@=!#qz'2g032hS@>!&[M%?Q1ef2f1O2S@!#{x&Kf1O2O3!|1%i311qpB113!'%\&1!'P=-!yX=J!yX/I!yX5Q?}O1Q!yN/IQ@0Q!yA;K!yA+@2Q!xB+!w^-!wV'Q!wQ4!wI$!vM+29!sC1<!sC/!vj-O3Q!vV/Q@>O3S@@!vT&!vK+L!vK/!vF1!'S[OL!vM/K!uK$S@A!'S^;P!'S^-O!'S^'M!'S^8NO!'S^&M!t/&!'S^>!xD4@A!x$BK!x$?M!x$F!vv5N!vv7!v^>!-PV-4L!z,11!u'8L!u'?N!u'O1ef3!#<]$!u1$O!u15!xyPP!uA/O!'YV@T!xv/S!xv+Q!xv9R!xv+Q!t+&!xv>!tl:!,K_-4N!w/13!w/8N!w/?P!w/R6!w/-R!w/5g033H!uh$?vp!$/]&Pp,!#>@$Op!&dq0!#K1n_p+04^p+04]!#K1%@B!#IK-@B!#K1=ap+04`!sm$!sc'C!#K4{j!#K46j!#K49l!#K4Dh!#K46i!#K49j!#K4Gk!#K4MkO1O2S@D!#ZD6!#s@A!$0k1?e!$0c,@E!sE4:!$1;&Y!s+$ZQ8`O3Q6^!$/B$!s[$F!s[&!s/,E!s/4!sJ~!$1@_!$1&&2!s624!$0:+8!$Df,@G!&]9C8Q8hO4!&]+-S@Hf8!sR:?iO4S@If5!$100!#_:C!&YYC!&Wr[8xQ8|O7S@J!t1D!&UjZ8{Q8~O7S@K!sg[}Q90O7S@L!$$W|!$`Q,!#R/?I!#Sh/!$'0a?IQ6p!$ft-!srA!$'O[?o!$/y1!#eM;?KO7S@MO8O8S@N!$%Xt!s+${!s+$!$%BZ95!$_j%9:Q9<Q9=Q1KQ9>!$^h$!$`2$!'3F$;f7!$#S$2F!$$I$KQ?r!&Pj$!sW$?O!#f`3!s+S!#~bT!#~\An!#~\H!#@p$k!#~S'k!#~S'nO!,+e+!sM&!+,a$!$^z$0p!,|T&Hp+02Tp+02`p+02ep+04cp!'WJ&e!&P]/!#hw~!#hw\UQ1pQ!#r;$S@!#>'%@!-@m0eO:Q!0\$&34b!#Ah&O2!#C>%P!#C>>R!#C>&O3g0369p!#fX+!#eF$p!#sg%@P!su&Q!su?!->,&3S@QQ2TQ@3p,1Cf0!#C$n!#B>$p+04^!#BC&R!#C$/R!#C$=bp!#C,'!sc'S!#C${k!#C$6k!#C$9m!#C$Di!#C$6!+;?+MQ!#At/!#Bq8l!#BqMl!#Bq$T!#g&i@M!#7C'@M!#6gHS@U!#5k&KQ3mQ1Lf0!'lR%1KQ77Q?Z!#cy6S@Vf0!#3%82f!#d#~!#d#^!~T3@!-Hd$@W!~T&W!~T1Q9B!sX$HQ6b!w2$g037RS@XQ2TO1Q6a!s;$!'85'@3!+Gm&;r!s6&!sQ&O3S@YQ;q!sO,@!%l&$!'^Z%@3!#O>$YdO3O9!#3q+8fQ@PQ2SQ3q!tz$Q2!$%9$?~Q@Q!#Om&O3g03:=!#3],W!#RD%!,r}'4TO3S@Z!#Pw+R!#3h>T!#Pw2S@[Q2N!#3mh!#Nl%!#3O&C!#3O=cp!#3T'!#s\~!#Ny,!#3L/l!#3L9n!#3LDj!#3L6k!#3L-T!#3LCm!#3LMm!#3L$\!#3L1@UQ!}\7m!}\%g!}\~!}\qZ!}\%]!}\&]!#=217!|?,;[Q@ZQ2RQ7;!s]$Q2N!|?+[!#iR+2NO2S@^!|J&=2p!,W}$!#za%p!|I%R!s8$!sR&_!|a&W!|a$S@`p!#=P&Q!$e+%1J!s+$!'B@%f0Q6<O!'Bv'!$$_Bg03>JS@a!#K=U!'9p$Q!#km,3Q;!&DG,S@bO2S@c!+/,/;;O1S@dO2S@e!#KJ&6!$%O;!#4d%bQ@dO3Q;D!y{%!'C='!'E++J!uk&e!+7R%!,}I$4PO6!vC;2N!vCMQ!v>W!uo/!#n`$f!ugO7!ugC!u7%!ug6!'sp-!%D$%!s8$!$1\$!s80@!s84E!s8,!v3xf!+5'0!yK$@6O1S@!-Md$@h!$4|+!vED7Q@h!vE76?Q2NO1e!+nb$Q@_O1S@iO1eg03>nS@j!sg,!#ss/!s/$!#sf+k!s/'lO3S@m!~|,6G!}[&Y!xH$O1S@nO2S@oQ1LQ@n!'AI%!#6_%!t90!t3$!t#,pO3S@qQ1KQ!sb+5}!sb-@m!'NP%@7!vP$0p-0f0Q;Dg03?IS@r!s6%!s-';D!s1:7dQ;Di321pn01132000310000!s'$00Q;D!s?/132!s'$!s?A!s[C29000300!sA,i331epB0133Q1jQ@lf0O6!uD&nS@s!w$6Z!w$+tO2S@u!vD$t!w$&f0O!$L~$ai341Y!t$$4Q@q!vS:!v0+!v,$!u52!v'4!u55!u0-p!u0&Q!u'%!tf+!x+%!tf,!ta%O4Q6FQ2NQ6G!zK&vO2eQ6FQ@iQ!s2&!|{~!|{,;:!z6%w!|sQw!#4:?2NQ6H!#4:%!s:'@i!s:+!#6~%Xp!'E+%10!#7&'!s;%WO1!$xR+!#Cja!#OV$S@x!#Cm&!%-C>dp!#Cr'!#P>&y!#B?5S@z!#Csh!#Ol&S@{!#Cv/m!#Cv9o!#Cv7S@|!#Cy/!#jz%}!#C|2l!#C|-!$z?2@~!#D#5n!'Re5A0!#D&;nO!#m=0!sU$!xN$!$G[>!$FUA!#b,/!#PS?!y_-f0O3!#P1$!yk+oO1O!%6m$!#E<~!#E<Y!tp$U!#=H$J!#@1+W!|1/KQ1LQ6Cf0!x3$f0!+Zr%SA2!|9f@xQ!{;,!z{/!{G;!{;4@{Q@|Q@}Q@~QA0Q!xfE!#ifkg03@MQ1!$GN1`O1O3SA3O2Q!%PVL!$M]$A!$>,+SA4!#Wm'A4!#WmBQ10QA2!wq,!|~%f!+_e&!|#-!zV$W!zV&fn!#8l%!zX~!zX[W!zX-KO6!$L=Du!#JWZ!+WB'Q!'i^'5rO2SA5!x%HA5!s^,1t!$R`,!#:m<!wm%!+\:%5!0d7%5r!+\+%!#:v+!sN02!';/%2T!sN&e!sG26DQ@`O1SA6!sO%A6!sO'OD!,ln+Q@_Q!#Ny%!%3U$[!%4++UQ2xO2SA7!$N+&!%5x%!0M23:!0C49:!09j9:!00|9:!0$j>:!/y>9:!/r@9:!/o}9:!/o}9:!/o}9:!/o}9:!/o}9:!/o}9:!/o}6:!/NN+SA8O2SA9O2SA:O2SA;O2SA<O2SA=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO!$0W&z!x23|O2SAE!x2/!sB&V!0RI+SAF!xP0~O3Q!sz>30O2SAG!sz&!sb-!t$,!y#'SAH!t$/!xz$ACO2!t&=4O2SAI!t&0!sj-!t0+!yq+SAJ!t005O3QABO2!t2?7O2SAK!t26!sr-!t8,!zk'SAL!t8/!zf,AA!t='!t?;!x@$M!t?<!t#-!tE,!{r0SAN!u\0<O3QA@!tE,!tG;!yM$O!tGB!t&-!tM,!||'SAP!tH0AO3QA?!tH/!tJ;!z]$Q!tJH!t2-!tP,!~6'SAR!tP0EO3QA>!tP1!tR;HO2SAS!tRN!t:-!tX,!#3P&SAT!tX0JO3QA=!tX3!tZ;LO2SAU!tZT!tB-!t`,!#4r&SAV!t`0OO3QA<!t`5!tb;RO2SAW!tbZ!tJ-!th,!#6D&SAX!th0TO3QA;!th7!tj;VO2SAY!tj`!tR-!tp,!#7v&SAZ!tp0ZO3QA:!tp9!tr;\O2SA[!trf!tZ-!tx,!#9X&SA\!tx0^O3QA9!tx;!tz;_O2SA]!tzl!tb-!u$,!#;B&SA^!u$0`O3QA8!u$=!u&;aO2SA_!u&r!tj-!u0,!#=40f0!00F5!u#8!#`D%?QA7!#AQ1AE!#;I%`!s:-G!#:S%a!s:-I!#9U%b!s:-K!#8J-c!s?-M!#7<%d!s:-O!#5~%e!s:-Q!#4`%f!s:-S!#3:%g!s:-U!}d&h!s:-W!|-&i!s:-Y!zH&j!s:-[!xZ&k!s:-]!vd$SAl!s7'_!#@n%mO2SAnO2SAoO2SApO2SAqO2SArO2SAsO2SAtO2SAuO2SAvO2SAwO2SAxO2SAy!,7D$aQ@jQA`QAyp+03]!s4$aQAxp+03Y!s4$bQAwp+03U!s4$cQAvp+03Q!s4$dQAup+03M!s4$eQAtp+03I!s4$fQAsp+03E!s4$gQArp+03A!s4$hQAqp+03=!s4$iQApp+039!s4$jQAop+035!s4$kQAnp+031!s4$lQAmp+02!s'$l!%IB&!s$7Q1ef9!{S$f4Q3aQ73Q74Q@>O2SAzO2O6!sG&_!sG%_Q!s<0\!s<%\!s<1V!s<%V!s<1R!s<%R!s<1L!s<%L!s<1H!s<%H!s<1B!s<%B!s<1>!s<%>!s<1:!s<%:!s<17!s<%7!s<14!s<%4!s<10!s<%0!s<02|!s<$2|!s<1x!s<%x!s<+!1$6$9O2SA{eQA{g03A0!$P\$!-Y0%!$Pr%!$R2'!-?8-4!-?8'4WO3SA|f:!$Pj/U!#~q>WO!$Pj6^O3p,2FPf2f1f0!#5B/V!1H{%!%\x0!#w'$O1!#bi'zp+04?!#JZ$1uO2f5Q1u!ug+!}#$!sB%!$`P$t!$`$+1t!%[z&!1J/'A|O1SA}!t,%e!t]3z!t]5]!t]8;!tA&z!t]%z!t]=y!t]-y!t]/]Q!tU<~!tU4!#`u$!tU47!t9&~!tU%~!tU=}!tU-}!tU-20!tU<!1:i$!tU16!tU83!t9%25!tU$25!tU<24!$eU,4!tU/6!tU-!#X8v@eQ6}Q!#xF'!#ktD}!#|D/!#ui%A~!#X,L@dQ@!'oO%@7Q!s`$!#X$3<!}2%1LQ2Ng03BNSB0O!#X$-<Q1IQ7;!zu$O1SB1!sT%B1Q!sO'!#kmb!#k,$SB!$0\'!$}:>fp+04!y5$d!$0\;SB3!#kjh!#k:&SB4Q!#kj-o!#kj85!t];5!#kj/!$/M$B6!#kj2!,H,+!#jy0oO!$Y83SB7!#ky450!#ky5B8!#ky:50!#ky5B9!$0}95!-s2%j!$0}~!$0}kA}O1SB!%NX%B!/nD0!zoaB2Q!ytbB4QB5QB6QB7QB8QB9!$]PP?f!$\h$B;!s:&!s/]!$\%8!$[qG!s+&e!$[g-f4Q!$[i1!$[B,@I!sQ/!$[,~!$[,-!$Zff!$ZGD!$Z$E!#8:>!%Z$+!%_:%!%]OK!%^eE~!$Gp+!$Wg3!$Wi~!$Wi`!$4E$mf6f:O2f7O3Q!%Wx$1Mf8O2Q!&8/$?NfEO!$Wo%Q1Lf;!%Y8$!#5~-!s+\!$Wqr53!$WqIv!#6j%!#7J+!sg-!%Wm+o!#79,!s'$5p+02Ap+02Mp+02Y!$Wl&3:p+03>p+03Bp!+#8&jO!+$w$!#7k~!#7kbo!#7k%<!#7k%<!,``+2O2eOB!$vaKf<Q1lg03CbSB=!$tY1W!#Jm>Y!#Jm:SB>!$yg52M!#Aa%!#LG'\!#LG-[!#LG'YO3SB!'^q'!2#q%!$x=/B?!$wt$g03E9SB@!#s?$UQ1pQ!s_%SBAQBAQB!/$A;!v<M=Q1lQ!v74X!v7?Z!v7=B!v7H!0B0-4!0B0'4ZO3SBC!v7@C!${,%!v21!sZ$SBDQBDQB!/LS9!$}%OZQ!${;,Y!$}%@^!uC/]!uC+[!$}%8\!$L/'[!t+&!%&y@!x,C?!x,8Z!x,?\!x,=E!x,H!-[Q-4!-[Q'4\O3SBF!x,@F!x,8!'zu$BGQBGQBE!v-3!uyD@!uy8[!uy?]!uy=!%:[12!uy9`!uy/_!uy+]O3SBI!uy@If2!uy6!sZ$SBJQBJQB!0\H1!zxP!0D9-4!0D9@4!0D9-4!0D9'4_O3SBK!z{7`!z{+!0D<$4!0D<?!ww<B!ww8]!ww?_!ww=!%1s14!ww0BK!wS@Kf4!wS6!sZ$SBMQBMQB!0[L'!uD;C!uD8^!uD?`!uD=!%0015!z=9!-O--4!-O-'4`O3SBO!uh+1!uh6Of5f1!uh4!sZ$SBPQBPQBNf1O5O!,fbP!0A/-4!0A/@4!0A/-4!0A/'4cO3SBQ!z57!0A2'4!0A2$4a!%45PfE!wi8`!wi?b!wi;!wf17!wf9e!uY/d!uY+!$DI%!wc$3!wc6Qf8f4!wc4Q!wc%RQBR!u60a!u6?c!u6;f4!xK$!w^6!-B~-4!-B~'4dO3SBSf9f5!th4S!th%TQBT!th0b!th?d!th<5O5!z3P!0>I-4!0>I@4!0>I-4!0>I'4gO3SBU!z37!0>L'4!0>L$4!0>L>!t<3i!t</h!t<+fO3f;f7!vf4U!vf%VQBV!vf0e!vf?g!vf<8O5g03FOSBW!vkMi!vk/h!vkAm!uU/l!uU+j!#A%8k!vh+j!t+&!vh9f=QBW!tvDh!tv/g!}D1>Q!2Hi'!u/9l!u//k!u/+iO3f>!u/5j!u/+i!t=&!u/1f9Q@j!tv;!-<g-4!-<g$SBX!ty+=Q2Of9!s=&Y!t|9!-<~-4!-<~'4hO3f=f9O4SBZ!u#1i!u#+!-=%$4ff9O5SB[O2g03Fi!tw,!tX-KQ!%Bc6f!z9?h!z93SB\!%Bf/QBYfGf5O7Q@jQBZQB[f1Q?!$K`$!tx,0!w54!%Vt$gf:O!#W&$9!,+s&!}I,0!|J&f0f0!u$0g!u$?i!#<`<]!t<,f0!x^1`O6!}`,!w#1i!vN%!un&^O3f9!}+$H5!yW8j!{j3gQB]f:g03IP!sW;!sM'g03Jk!1ud,Q1!-#i&:4Q:4!s@+g03LGO2SB^!,Ka$!,QG&31QB^O2O2SB_Q4y!#8K$!s1$g03M]SB`!tP-!0Ce'!${M%4i!w'0i!w'?k!w';O5f0!t@+O!v@$p,1C!t7&!0<\$4l!t4,l!t4?nO1O2SBaO2SBbO3SBc!zD,dQ3DQ@^g03PL!t4;BcQ:NQ@4g03Qc!sK:!t^&2QBbg03S:!v?-!sI'!&Tq>!#gc$!#gu-!%-&A5;p+05:p+05!,cW&Be!#n:%f!#Xa%Be!#o~<5=p+05<!sp$!#o~=g!#o~g5F!#o~'h!#o~-5FO!#o~8H!t]:i!#o~-5!&31$Bj!#o~15!&%:+!#n~0!t<$!sy3k!#o~5G!#o~6l!#o~;G!s~2!sU$!$P{$!$\y]}Q?=!$\yLLf0Q?L!tS$!$UG$3!$\p~!$\p`?[Q7HQ8JQ7H!vl$mQ?2!,cn'!06T,!uU$=!|C`BfQ!{&bBhQBiQBjQBkQBlQ!xF%!%3kW!%Eb@A!&J`9!#lwD?=Q71!&UJ$!%G@+!%r9O!%r6%4~O2!&|f+!%qs$?!wY${O2f!{H1!%qx+!&y3'31p!/j`$!t7$!#gQ~!#gQY!z%,Q8JO1SBn!z,0eg03TTSBoQ1BQBbO2g03U4SBpQ8JQBaO2O6O:!zL~!zL\!#3laz!#3lQ|!#3l,!+N@+SB!wX%!#3u~!#3uj:N!#3u+5J!#3o~!#3ob!xI[!~x&z!~x,{!xTN!|6$|!&5V%mf!,4H$!xd'Q!xW~!xWa!xK+!~7$5JO2eQ!~+%@4O2Q!~#%@3!~#~!~#~!~#FW!~#RY!#>m-C!~#,!w:%!~#~!~#`7A!~#,3D!~#->!~#~!~#~!~#HWQ7M!~#&X!~#SYQ!3,%$!~#$=!~#/!xW~!xW`!xK-Q7A!xL+!~++^!~+%!%?x%!~+$!#QI/o!#QI'!#P8-Bd!#Pl+ei353Fa!yG$35i363Fa1!s3$6!-'c$n2!%0`%1012!s/$0!$@W$aO6g03VG!#T2:QB]f:f0O6O9i373MF2pB2137!sH&h!#U~'!$O|&!tD$7i383HE!t^%8!tQ+1!tQ5012ai393MS!sS%9!sS'1!sS<:2M!sR%:!t#712:!sR-;2R!sR%;!sR?2133i3<3HF!yG$3<i3=3HX!s3%=i3>3HM!s3%>i3?3HM!yt$3?i3@3HMa!s3$@i3A3Fr!w<%Ai3B3MS!s3%B!uIEC2R!sR%C!tuED4Wz_!tO%Di3E3Lc!&D}$Ei3F3Lw!s3%Fi3G3Lh!s3%Gi3H3Lx!s3%Hi3I4G30!sh%Ii3J4Ws!sv&Ji3K4Wf!s4&Ki3L4C48!|_$3Li3M4C2!}M%3Mi3N4C41!}g$3Ni3O4C4!tr&Oi3P3H!tJ&Pi3Q2K!s2%Qi3R2EK!s2$Ri3S2C!s2%Si3T2CW!s2$T!s+%i3U2S!w9%Ui3V2H!|`$3Vi3W3_H3!vJ$Wi3X4Xmsg!s4$X!y|EY4Xret!sT$Y!sTEZ3_H!yR%Z!sSE[3_H!x0%[!x\E\3_H!s3$3\!t$E]2_H!sR$]!t#E^5Xwrap!sU$^!sU=i3_1X!vn$_!t$%i3`2Zz!s2$`!t`Ea2Zs!sR$a!sR?!%>G$b4FpZs!t:$bi3c3FpZ!s3$ci3d4FpS!sA%di3e3FpS!s3$ei3f3FpF!s3$fi3g3CP!x_%gi3h3CP!w[%h!#5/>!tw%i3CP!w[%i!sS?!tx%j3AmI!sS$ji3k3HN!s3%k!t5El3I47!sS$l!sSEm3HI!xj%m!w0En3AmZ!sS$n!sSEo3DZF!sS$o!sSEp3DZS!sS$p!ymEq3Z!uW&q!t$Er3HZ!%BH$r!sSEs2H!uV%s!sREt3Am!u%%t!sSEu3Am!v'%u!sSEv2D!t#%v!v&Ew3S!v&&w!t#Ex3HS!v&%x!sSEy2H!tT%y!sREz4HFs!~F%z!sTE{4HFA!tV%{!sTE|3HFA!sS$|!sS?!|D%}3Rin!sS$}i3~4Rpu!#6^$~!t6D403RlfpB0140!sSE15Rhold!sU$1!sUE22Rb!sR$2!sRE33Rnh!sS$3!sSE42R!sR%4!sRE52R!v9$45!vfD463F1!s_$46i472F4!s2$7!s_+!#3V:482F3!sR$!#BDD493F31!sS$9!sSE:3F29!sS$:!sSE;3F28!sS$!#BF'!|Q<4<3F22!sS$<!t$E=2F!|}$4=!sRE>3F2!vc%>!sSE?3F2!vX%?!sSE@3F!#KP$4@!sSEA3F1!v'%A!sSEB2F!w+%B!sREC2F!s~%C!sRED2F!w&%D!z;EE4Hb16!sT$Ei4F2RG!s2$F!z<EG3G!$Qm$4G!xf+!sS<H3G1!tb%H!u6EI3G3!x:%I!sSEJ3G1!vd%J!sSEK3G!#gW$4K!sSEL3G2!}B%L!sSEM3G2!|n%M!sSEN2HF!sR$N!sRA3Qi4O2W!s~%Oi4P2Ei!s2$Pi4Q2Er!s2$Qi4R2Eo!s2$Ri4S2Ep!s2$Si4T2HT!s2$Ti4U3Hck!s3$Ui4V2Hm!s2$Vi4W2HX!s2$Wi4X2HM!s2$Xi4Y1!s1%Yi4Z1R!s1$Zi4[2!#LU$4[i4\1!tP%\i4]1c!s1$]i4^1s!s1$^i4_2fl!s2$_o").
Qed.

  (** HCRC's code from its entry with no record (ca_hd v = 0): ENTRYA without s11 and frame 504 (COMMENT's code falls
      into +0x2c0c with the byte count in s11 and &check's shadow address in frame 504), and (r2) with frame 496 stale
      (LMEMAN: COMMENT leaves its entry's next there); (r2) the model facts it reads, RGA and the check's range, in
      place of pinvc (COMMENT's code reaches +0x2c0c mid-arm, where pinvc is not at hand) *)
  Lemma hcrc_coreA : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    ca_hd v = 0 -> is_mode s = HCRC ->
    LMEMAN v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    cell s6a_segs M (FA + 504) 8 (Z.shiftr (S + 56) 3) ->
    RGA v (mkW s c r) -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw (pca_arm HCRC)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v (mkW s c r) M (arm_HCRC (mkW s c r)) R' M' pc'.
  Proof using C FP.
    intros s c r R M HD0 Hm HMN HX HF HV H1 RG Hck.
    pose proof HMN as (n0 & HM). cbn [wset_r w_r] in HM.
    set (r0 := irset_next r n0) in HM.
    assert (HX0 : LXA v (mkW s c r0)) by exact HX.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs M (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (is_flags s)); [exact CF|].
      change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hfl : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    pose proof (hcA_land_mod32 (is_flags s) 512 ltac:(lia)) as EF.
    pose proof (ia_fs v _ _ 344 _ HM ltac:(unfold ia_fslots; ia_inl)) as C360.
    replace (pca_arm HCRC) with ihc_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0|Hf1].
    { (* ======== FHCRC clear ======== *)
      rewrite (InflGzHcrc3.arm_HCRC_skip_run s c r Hf0).
      (* r2 (             ): the placed InflGzHcrcA1.ihc_nofl takes no `bits` / `0 <= bits < 64` (its proof uses
         neither; About in a      ), so the 11-15 call's (ir_bits r) and its bound are dropped *)
      destruct (ihc_nofl M R FA S ZP (is_flags s mod 2 ^ 32) F9 F29 F25 HFA HS HZ Hfl Zs CF32
                  C360 RNG FpF FpS FpSs ltac:(rewrite EF; exact Hf0))
        as (R1 & MS1 & B12 & B27 & Fr1).
      destruct (hcrc_tailR s c r0 r R1 M HD0 HM HX0 RG Hm eq_refl eq_refl eq_refl eq_refl
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  H1 B27 Rput ltac:(lia))
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2]. }
    (* ======== FHCRC set: NEEDBITS(16) ======== *)
    destruct (hcrc_nb v C RNG FP s c r R M (is_flags s mod 2 ^ 32) HMN HF HV RG CF32 Hfl ltac:(rewrite EF; exact Hf1))
      as (R1 & r1 & [(EN & MS1 & HE1) | (EN & MS1 & LR1)] & Ep & Eo & Er & Ei & El).
    2: { (* the input ran out *)
      rewrite (InflGzHcrc3.arm_HCRC_leave s c r _ Hf1 EN).
      exists R1, M, pca_leave. split; [exact MS1|].
      cbn [arm_postA]. split; [reflexivity|].
      split; [| cbn [w_r]; rewrite Ep; apply mfA_refl].
      unfold loop_postA.
      split; [apply LMEMANS_of; exists n0; exact (lmemA_rset v (mkW s c r0) (irset_next r1 n0) M HM eq_refl
                                           ltac:(cbn [ir_put irset_next]; exact Ep) ltac:(cbn [ir_out irset_next]; exact Eo)
                                           ltac:(cbn [ir_ret irset_next]; exact Er))|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR1]. }
    pose proof HE1 as (HF1 & G21 & G24 & G26 & G19 & G30 & G12 & G27 & RG1 & Hb16).
    pose proof HF1 as (F2a & F8a & F9a & F18a & F25a & F23a & F20a & F7a & F22a & F28a & F29a & F31a & F3a & F4a & F10a).
    cbn [w_r] in G21, G24, G26, G19, G30, Hb16.
    pose proof RG1 as (Rn1 & Rh1 & Rnh1 & Rb1 & Rhold1 & Rlf1 & Rput1 & Rin1).
    cbn [w_s w_c w_r] in Rn1, Rh1, Rnh1, Rb1, Rhold1, Rlf1, Rput1, Rin1.
    assert (Hh1 : 0 <= ir_hold r1 < 2 ^ 64).
    { pose proof (Z.pow_le_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)). lia. }
    pose proof (cell_lo M (S + 16) 4 1 _ (isl_wrap _ _ _ _ _ _ _ Sc) ltac:(lia)) as CW.
    cbn [iset_head is_wrap] in CW. rewrite Z.mod_small in CW by (cbn; lia).
    pose proof (ia_fs v _ _ 384 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
    set (r2 := irset_bits (irset_hold r1 0) 0).
    assert (RG2 : RGA v (mkW s c r2)).
    { unfold r2, RGA. cbn [w_r w_c irset_bits irset_hold ir_next ir_have ir_bits ir_hold ir_left ir_put].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Rin1))))))); cbn; lia. }
    assert (OKpost : forall R2 M2, ENTRYA v (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init)
                                              r2) R2 M2 ->
                     MFRAMEA v (ir_put r) (ir_put r2) M M2 ->
                     arm_postA v (mkW s c r) M
                       (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2))
                       R2 M2 (pca_arm TYPE)).
    { intros R2 M2 HE2 MF2. cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2]. }
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0|W1];
      [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0|K1]].
    - (* wrap & 4 clear: no compare *)
      rewrite (InflGzHcrc3.arm_HCRC_ok_run s c r r1 Hf1 EN (or_introl W0)). fold r2.
      destruct (ihc_chk_off M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs W0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*      (             ): hcrc_tailR's proof arguments as their own sentences (the one sentence was 2.4 s) *)
      assert (HF_t : LFIXA v R2) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
      assert (HV_t : LVARSA v (mkW s c r2) R2)
        by (unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
            iaA_keepr; repeat split; assumption).
      assert (H27_t : getr R2 23 = zw (ZP + 96)) by (iaA_keepr; exact G27).
      assert (Hput_t : 0 <= ir_put r2 <= NO) by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia).
      assert (Hnx_t : 0 <= ir_next r2 <= NI)
        by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold];
            first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ]).
      destruct (hcrc_tailR s c r0 r2 R2 M HD0 HM HX0 RG2 Hm Ep Eo Er Ei HF_t HV_t H1 H27_t Hput_t Hnx_t)
        as (R3 & M3 & MS3 & HE3 & MF3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      exact (OKpost R3 M3 HE3 MF3).
    - (* wrap & 4 set, hold = check & 0xffff *)
      rewrite (InflGzHcrc3.arm_HCRC_ok_run s c r r1 Hf1 EN (or_intror K0)). fold r2.
      pose proof (cell_lo M (S + 40) 8 2 _ (isl_check _ _ _ _ _ _ _ Sc) ltac:(lia)) as CK.
      cbn [iset_head is_check] in CK. change (8 * Z.of_nat 2) with 16 in CK.
      assert (EK : Z.land (is_check s) 65535 = is_check s mod 2 ^ 16).
      { change 65535 with (Z.ones 16). apply Z.land_ones. lia. }
      rewrite EK in K0.
      pose proof (ia_fs v _ _ 392 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
      destruct (ihc_chk_eq M R1 FA S (ir_hold r1) (is_wrap s) F9a F25a G26 HFA HS Hh1
                  ltac:(lia) Zs C400 CW RNG FpF FpS FpSs (is_check s mod 2 ^ 16) ltac:(apply Z.mod_pos_bound; lia)
                  C416 CK W1 K0)
        as (R2 & MS2 & B26 & B19 & Fr2).
      (*      (             ): hcrc_tailR's proof arguments as their own sentences (the one sentence was 2.4 s) *)
      assert (HF_t : LFIXA v R2) by (unfold LFIXA; iaA_keepr; repeat split; assumption).
      assert (HV_t : LVARSA v (mkW s c r2) R2)
        by (unfold LVARSA; cbn [w_r r2 irset_bits irset_hold ir_next ir_have ir_hold ir_bits ir_left];
            iaA_keepr; repeat split; assumption).
      assert (H27_t : getr R2 23 = zw (ZP + 96)) by (iaA_keepr; exact G27).
      assert (Hput_t : 0 <= ir_put r2 <= NO) by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold]; lia).
      assert (Hnx_t : 0 <= ir_next r2 <= NI)
        by (unfold r2; cbn [ir_put ir_next irset_bits irset_hold];
            first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ]).
      destruct (hcrc_tailR s c r0 r2 R2 M HD0 HM HX0 RG2 Hm Ep Eo Er Ei HF_t HV_t H1 H27_t Hput_t Hnx_t)
        as (R3 & M3 & MS3 & HE3 & MF3).
      exists R3, M3, (pca_arm TYPE).
      split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
      exact (OKpost R3 M3 HE3 MF3).
    - (* the mismatch: BAD *)
      rewrite (InflGzHcrc3.arm_HCRC_bad_run s c r r1 Hf1 EN W1 K1).
      destruct (hcrc_badR (is_flags s mod 2 ^ 32) s c r0 r1 R1 M HM HX0 Hm Hck HE1 Ep Eo Er Ei W1 K1)
        as (R2 & M2 & MS2 & HE2 & MF2).
      exists R2, M2, (pca_arm BAD).
      split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      cbn [arm_postA w_s w_r is_mode iset_mode]. split; [reflexivity|]. split; [exact HE2|].
      split; [split; [reflexivity | split; reflexivity] | exact MF2].
  Qed.
End HT.

(** HCRC's arm with no gz_header (InflCtx6a r10's arm_stmtA0) *)
Theorem arm_HCRC_simA_N : InflArmN6a.arm_stmtA0N HCRC.
Proof.
  intros v RNG w R M NPw HD0 C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.   (* HNE-2 A7 *)
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) HCRC) with arm_HCRC.
  destruct HE as (HM & HX & (HF & HV & _ & _) & _ & H1).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. InflArmLib6.open_pinv HP.
  exact (hcrc_coreA v C RNG FP s c r R M HD0 Hm (LMEMAN_of v _ M HM) HX HF HV H1 RG (InflGzHcrc3.hc_sr_check s SR)).
Qed.
(*                  , driver world: the     's statement back (NPA is pinvc's own bound here) *)
Theorem arm_HCRC_simA : InflCtx6a.arm_stmtA0 HCRC.
Proof. exact (InflArmN6a.arm_stmtA0_of_N HCRC arm_HCRC_simA_N). Qed.
End FXG.
