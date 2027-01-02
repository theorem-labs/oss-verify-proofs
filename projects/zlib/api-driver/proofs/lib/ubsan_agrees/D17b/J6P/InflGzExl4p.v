(*         (P2-C,           ): the P twin of                  (      , E12). EXLEN's header-crc tail on the dsl plain image
   (inflate + 0xef8 .. + 0xf28 .. crc32 .. + 0xf48 .. + 0xf6c .. + 0xf74): length := hold, hold's two low bytes at
   sp + 116 / 117 (the frame hole, InflGzLibp), s0 := ra (left), crc32(check, sp + 116, 2), t4 / t6 / ra / a1 / a0
   reloaded, INITBITS, check := the result, mode := EXTRA. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6P Require Import InflGzChk0p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzLibp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExl1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExlMp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExl3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzExl4p () := KReplay.lz_vm "#%D-I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH45Logic2eq!sb>4bool00C!wWf;!wW&Arms7hcrc_onK!tFA1I!wJ=Z!tdY4D17b3J6P9InflCtx6p5cv_hd!x]>Z!tW/!vY-3and00C56Stdlib6ZArith6BinInt1Z2leC!{/s7is_wrap!tC>t!u@@2!tat8is_check!tb<3powI!wri4LMEM00K!u;s2iw01!v9g:!s|&Inv4RINV!zbnNI!ssoO!ss`!~'$GzExl1p4ELJE!xk<6modulo!z5xflags!v3j4LFIXC8!ttVPropExec4getrK!#7OC1K!#3R64True01C9!tOU2E1:SymEx2Expr2zw!#3|ur_have!~@=add!z[nP0!u9t6ir_put!v9xlef!t#yhold!t#xbits!wvnI0!ttxnext!#@B9x00I!}bV6CatSim6msteps!#?$]2DP5DPImg5psegs!#3>`mkstC!#3>?7Z_to_bv!wz]D6P6Segs6p7s6p_rom!u&W7CatExec6wbyte!#6ykcv_S!#Hi:?!s<26BvBase=!v0$le_!tW$!#Dv;3nat!#H1-!sE71!#5,<sub!|5ns!#C=<3divC<!t8^!#=#+4p3FXG6ExlCrc5ECALL!u:nZP!ssj8cv_flush!#F,?3!t<eRod6p8A6P_JTAB!v%nR!#KGj6ic_ret!}GW5Hoare6ret_ok!#3J@4BvWf!uukic_sp!ssj9IMG6P_TO!yqk9INF_FRAME!swj;INF_SCRATCH!v`n!|Zl4ic_S!tgnI0!ssnP!ssoW!}wo!ssqN!#@98or!#WOk8ic!#61$!svj7ic_TOT!tmk7cv!suo8ic_hook!#F#nfa!sso!#6Lj6cv_opq!#5Tjic_nofas!#Gb8!#Pw$!#:Yno_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#W2Y6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbelow!swj6lm_ro!#e%eRod6p;rod6p_clear!toj5lm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#9hU3J6S8ISLayout7is_ptrs!#r&h!#bo/9iset_hea!#eht3w_!#Fcj7lm_lens!#=RZMemRel5cells!u^g6ZIface7arr_ge!#jDvs!uf%!v]mwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#4x9winC!$%v7not!}^w_wind!#72k5lm_in!w/vc_in!#tAv3w_c!x+no!tqyr!xhvc_outbuf!xhnz!#V}kizs6p!thnf!#=bj8iframe!tkl7!yK%c!#9z`4cell!y:t6ir!{7[!#7,9map_f!uaa6mapped!tcrZ!svrS!svrP!svrW!yCt5ir_in!#wZ;=pow_lt_mono_r!$?q<list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$B,>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$7{72eq!t<8!sr-=!sr0C!xi<4find!uvI3!{X<>pow_pos_nonneg!sN<:pow!sJ&!{}B2K!{}M2!u5D5Psatz06!sOK!tLO1!}'@3!sD@2!}'F8!z~E!$-F<!$Na&2!skE7!tZF5!#7A_5IS6hp;is6p_head_h!#It76eq_ind!t9lwrap_!#uq`!$/k%Com1p:cell_lo1_4!tqf<!tq$check_h!#9H<mod!|n$bound!~'69SatDivModCZ_mod!|s&!}F'!y5;9andb_prop!sI<4negb!$3e<eq!sC=4la!#4n3!$T822!uC+4Bool!s'$=negb_true_iff!t,<7eqb_neq!y[88!y[%_r!xfgExt1p<land_mod32_m!uL,5Lists7ListDef6Forall02I!#p2\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkE!y;<3app!t0d6NoVal!#Mm`<InflArmLib6p4famA!uoeF0'K!x<j5K!$NEc4e!#8@$!soj1!uQk1K!$d1?5Instr;branch_!sX&!u:j6!tIT2!#NV`<cell_read_at!#ArH!$D:=mul!$X3<of_nat!sF<9mod_small!#8c5;ZifyClasses;rew_iff_rev!sQB9!#5>$rph!sOB6eq_iff!sLB5mkrel!#7K8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Kf;3nat00!$NV_3rdn!$Z-eed!#C}C1!$LkRbytes_le_to_Z!#;'B1!#::`9scs!#:;i=!t`%_o!{F$!#MI73a!#3yn3!u%d7pins_ok!#Rg<prod00I!u$j0K!t7A!#S,E3!#J@E3!smE4!{bfvv!wGd8vb_go!#?Wo:bmod_range!s{nh!s{ww!s{,!wTd3vf1!wUef!wU'!|hdrg!sp$!#HQ`6region00K!smh!#6&a7fla!$T8$!#:5:snd!t1a6sok!t0@fst!#9EJ>Riscv!sE+8store_ok!xJd>symex_!sv'!$E_2Peano2le!$|'44Znat5Nat2Z6inj_le!$W{@;bv_unsigned!#>oA7!#B9%!#CK<to_na!#;+d8!{?&!|1e;!ve&ou!#Y^a!#N-0ilSx!}+a5aview!#RT[!uX,4RVal!}qa9sym!%3X%1!#3Rasentry!#3Rc!sm&!#@Tk:I!v?k!#WMa3run!{;e!v<$!t_%!#4t;6length!#74aregs!#4}\!x=+_reg!~'e6reg_i!v^e7changed!soesr_pi!$8z\!~i&sr_i!#:rbinv!wnd4s_pc!sia9mem!#LY_!v2+_log!%9s=N00!#:v@5bv_eq!#s[9x01!#d{;tra!x@c6sr_get".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(*      (           , the method of          's Ifw1         ): SymEx2Tac.symex with its five side-condition assertions left
   OPEN as goals 1-5 (scs, pins, vb, fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence.
   ob_sc .. ob_sok are the tactics symex runs in those assert branches, word for word; a caller proves them in separate
   sentences, last goal first. arm_symexP_open / arm_symex_open are InflArmLib6p.arm_symexP / arm_symex word for word over
   symex_open. The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* ob_sok_a / ob_sok_b0 / ob_sok_b: ob_sok in parts (         's Ifw1 split; b0 = b up to its lia steps). ob_fbq: ob_fb with
   two context-free closers tried first (SymEx2Tac.F0 is the constant 0; famA's bmod / hmod / wmod ranges, the lemmas
   InflArmLib6p.fam_side applies); without them each such goal paid several failing whole-context lia calls before
   arm_side's fam_side closed it (InflHdHd3p: 4.3 s -> under 0.8 s per run). *)
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b0 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_fbq :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; cbv [F0]; split; [apply Z.le_refl | reflexivity]);
  try (intros; cbn [famA]; first [ apply bmod_range | apply hmod_range | apply wmod_range ]);
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac arm_symexP_open P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symex_open DPImg.psegs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symex_open C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexP_open arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section ExlCrc.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  Ltac open_elje HJ :=
    let X := fresh in pose proof HJ as X; unfold ELJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26); open_fix HF.

  (** + 0xef8 .. the crc32 call: length := hold, hold's two bytes at sp + 116 / 117, s0 := left *)
  Definition ECALL (r : iregs) (s : inflate_state) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrP.f_inflate + 0xf40)) /\ getr R 2 = zw (cv_sp v - 224) /\ getr R 10 = zw (is_check s)
    /\ getr R 11 = zw (cv_sp v - 224 + 116) /\ getr R 12 = zw 2
    /\ getr R 8 = zw (cv_S v) /\ getr R 9 = zw (ir_left r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4
    /\ getr R 22 = zw (cv_S v + 168) /\ getr R 25 = zw A6P_JTAB /\ getr R 20 = zw 16209
    /\ getr R 18 = zw (ir_have r) /\ getr R 19 = zw (cv_P0 v + ir_put r) /\ getr R 23 = zw (ir_hold r) /\ getr R 24 = zw (ir_bits r)
    /\ getr R 27 = zw (cv_I0 v + ir_next r).

  Lemma exl_tc_call : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 AddrP.f_crc32)
           (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8))) s6p_rom)
      /\ ECALL r s R1.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflGzExl4p ()) [] "#2VVp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&!sX$@O1S1AO1pB1!ty%8AS1Bg008[S1Cg009;f4O1g00:SS1DO3Q!sD$;3S1Eg00;QS1Fp,1v!sI$<^S1GO3g00=<S1Hg00=WS1IQ1Gg00>3S1Jf6O1O2g00?LS1KQ!s7%g00?hS1L!ta&MO2O2Q1HQ!s`'@FS1Nf7O1O2Q1KQ!s2%g00A`S1OQ1L!v&/P!s6$!ut$QO2S1RO2!t>$B=p,1vg00CKS1Sf8f7f6O3f4!t|$DaS1Tg00F5S1U!uD+GBS1V!s4%f7!sN$HOS1W!sn&I]S1Xg00J=S1Yf:O1Q1OQ!tM&!wH$ZO2S1[O2f9f8f7O5f0Q!sc%Q1XQ1Yf;O1Q!sF$:f9f8O5Q!vO$KWS1\p,1vf9!u{&HQ1B!x+%LcS1]f9g00MeS1^Q15!us'1Q!xs%_O1S1`O1S1ag00NHS1bO3S1c!uy$NdS1dg00OiS1ef:O1O1O3!t-+Q1]f9Q!s|,1Q1_!vq%fQ!sl%gO2Q!sg$QBS1hg00Q_S1i!vM+RlS1j!s}$2!t#@3O1!sw&k!sw'TDS1l!t`G1Q!|#%mO1S1nO1S1o!sr&p!sr'U]S1q!sr,!so7!|N+1!yM+rO1S1sO1S1tO1S1u!s|&v!s|'W6S1w!s|'O2!s$%!tx<!so$x!sj&y!sj$!xc&<!xc&!tk=!u\%!t^$zO1S1{O1S1|!sr&}!sr&hg00XOS1~!wD+Y\S20!wD,!{\&[5S21Q1>!s%$Hg00[OS22g00\SS23g00][S24p,2fxf;g00^]S25Q1<!vE1!vH%2!tj'!s858!v6$!s$$S26!s3,!s=/7O2S28f:g00_CS29O5Q!tH'0Q!tC9!t@/1!t[:!x-%2:O1S2;O1S2<O1S2=O1S2>!tW7O1S2?O2S2@g00`OS2AQ!s%$f:!vw+aRS2B!vw%!ta-{O1S2C!sg%DO2S2EO1S2Fg00b^S2Gg00c[S2HQ!s%'g00d:S2I!sX%JO1S2KO1S2LQ1qf<!wn$3!tA+dYS2Mg00e6S2N!tI4!s%$2;!sp%OO1S2PO1S2QO1S2RO2S2SQ1LQ2>O1S2TO2S2UO1S2VQ2G!tY$IO1!tB4Q!sZ%11Q2=!s~%WO2S2XO1S2Y!s_-g00fCS2Z!sg&!#5:&MO2S2[!{l$3Q29O5O3g00f`S2\f<f>f0O3O2i202R1pB0120O2f0Q!#5/%;!#5/0Q1]f<Q1c!{A&ef!t_$!~f2<Q!#4,%Q1hQ!#3{&Q1j!sS$2!sU7!#3c$Q1l!sv;!#38$Q1q!sG,!sD-!~X%Q1w!sD'!~S8<Q!~=1?!~=8<Q!}o,Q!}j'Q20!u3,!t#+!t&-=!v2/>!u:6=!v2;>!v28=!v2/!sv:!v2,>!v23=!v2/>!v2>=!v22@!v28=!v2;!u3+O2Q!#4j,Q22Q23!#39'?Q28f>Q!#3M2@Q!~-+>Q2F!{/$!}#$@!{c&!{|4!s?+!{\/Q!{W%@O1Q!{L2Q2\f@fB!{G%!{A/!uw-?!x#/@!w/6?!x#;@!x#8?!x#/!sv:!x#,@!x#3?!x#/@!x#>@!u-$S2]!u1&A!t96@!u1$S2^!u46A!u48@!u4$S2_!u7&!s|:pO2S2`!u:&A!u:3@!u:$S2a!u=&A!u=/!sq0A!z<$S2b!z?,D!z?8A!z?;B!z?HCQ28fB!z??B!z?0D!z?;D!z?>D!z?9DfF!z?1!#I3$f0!uT,B!zB/C!w96C!zB;D!x48C!zB/D!sv9!zB,D!x-3C!zB/D!x'<D!tc;E!tc8D!tc/E!tc6D!tc/E!tc3D!tc/E!tc,!si0E!#4|1H!yc8E!yc;F!ycHGQ28fF!yc?F!yc0H!yc;H!yc>H!yc9HfJ!ycCF!w];G!w]8G!w]/H!w]6G!w]/H!w]3G!w]/H!w]:H!t2/I!t26H!t2/I!t23H!t2/!sD&!t02I!xg2L!xg8I!xg;J!xgHKQ28fJ!xg?J!xg0L!xg;L!xg>L!xg9LfN!xgCJ!w+/K!w+6K!w+/L!w+3K!w+/L!w+8L!sg/M!sg3L!sg/M!tN6M!wk2P!wk8M!wk;N!wkHOQ28fN!wk?N!wk0P!wk;P!wk>P!wk9PfR!wkCN!va/O!va3O!va/P!va6P!va2S!va8P!va;Q!va-!s}/Q!s}2T!s}8Q!s};R!#3`'!w^=SQ28fR!w^?R!w^0T!w^;T!w^>T!w^9TfV!#D24!uL'S!ur2V!ur8T!ur;U!ur'fI!#MI&U!v|2V!#V/&P!#Uo$2!#>'%2SO1S2d!xQ2!sT+M!sT&e!sT&!#RD%O1S2f!sZ;!#Q<$4O1S2gO1S2h!sj&i!sj$g00h:S2j!so,k!so>mO1S2l!sg&m!sg'iGS2n!sg,o!tXA!sj$pO1S2q!so&r!vd+!#Te52Q11Q!u0%s!{d$!t2$tO2S2uO1S2v!t<>1!sb$:O1S2wO1S2xO1S2y!tD&z!u5'jW!#W>6!tI+!s[${O1S2|!tN'!tV,}O1S2~!tQ=2<O1S30!tA%31!u_&!uS$2w!si$32O1S33!u<AsO1S34O1S35!sq&6!u4'k5S37!~s4!w:1!v]$38O1S39!sf&:!tY,!#Z86!ub63;O1S3<!twA3O1O!#aT%3=O2Q1]g00lES3>!xG&3=O2S3?!|V/!si/7O1S3@!sg&A!sg$Q!sb,AO2S3B!#EP&!s$/!#3l=XQ28fW!#3l>W!#3l/Y!#3l:Y!#3l=Y!#3l8Yf[!#3l<XQ!~T$!~L4YQ!~>$!~04YQ!}j$!}W4YQ!}A$!}-4YQ!|h$!|04YQ!{b$!zu4YQ!z_$!zJ4YQ!z+&Q!z#6YQ!ya$!y-4Y!xX$Q!xX1Y!x1$Q!x1:!se/Z!uz:Z!uz:Z!uz:Z!uz:Z!uz:Z!uz:Z!uz?Z!uz:Z!uz7Z!uz=!{'>\Q28f[!{'?[!{'0]!{';]!{'>]!{'9]f_!{'=\!wo:]!wo:]!wo:]!wo:]!wo:]!wo:]!wo?]!wo:]!wo7]!wo>!sc/^!u`:^!u`:^!u`:^!u`:^!u`:^!u`?^!u`:^!u`7^!u`;!zO>`Q28f_!zO?_!zO0a!zO;a!zO>a!zO9afc!zO=`!wU:a!wU:a!wU:a!wU:a!wU:a!wU?a!wU:a!wU7a!wU<!sa/b!uF:b!uF:b!uF:b!uF:b!uF?b!uF:b!uF7b!uF9!ys>dQ28fc!ys?c!ys0e!ys;e!ys>e!ys9efg!ys=d!w;:e!w;:e!w;:e!w;:e!w;?e!w;:e!w;7e!w;:!s_/f!u+:f!u+:f!u+:f!u+?f!u+:f!u+7f!u+7!y?>hQ28fg!y??g!y?0i!y?;i!y?>i!y?9ifk!y?=h!vy:i!vy:i!vy:i!vy?i!vy:i!vy7i!vy8!s]/j!tj:j!tj:j!tj?j!tj:j!tj7j!tj5!xc>lQ28fk!xc?k!xc0m!xc;m!xc>m!xc9mfo!xc=l!v_:m!v_:m!v_?m!v_:m!v_7m!v_6!s[/n!tP:n!tP?n!tP:n!tP7n!tP3!x/>pQ28fo!x/?o!x/0q!x/;q!x/>q!x/9qfs!x/=p!vE:q!vE?q!vE:q!vE7q!vE4!sY/r!t6?r!t6:r!t67r!t61!wS>tQ28fs!wS?s!wS0u!wS;u!wS>u!wS9ufw!wS=t!v'?u!v':u!v'7u!v'2!sW/v!so:v!so7v!so/!vr>xQ28fw!vr?w!vr0y!vr;y!vr>y!vr9yf{!vr=x!ud:y!ud7y!ud0!sU/z!sU7z!sU,!v9>|Q28f{!v9?{!v90}!v9;}!v9>}!v99}p+01@!v<=|!uM7}!uM,g00mRp,1vp,1CO2g00n`!#]7/!$@r2g00oaS3C!s<-O2d!zD$1g010D!ss,!v~$IQ1hQ1hg011Qg012bS3DO2g0143S3EO2Q!$8j&!sV&K!s7+!$ER+2{O1S3FO2S3GO2!u>$EQ1XQ!$9M/9O1S3HO2S3IQ1GO3S3JO2S3K!t;$5F!te2KQ1GQ!#gI'2S3L!s='h!s=+!tI$PO1S3MO2Q!tI2!sJ+MO2S3N!tA&OO2S3P!tA$6S!tA8B!tA,Q!tA-!#gK912Q2Q!#c90RO2S3S!t]3!sf'!ux%T!t]&UO2S3V!t]$7_!t]7!#lQ&O2S3W!t],!#lh'!$JX&!uv&S3X!xC&3@!sB-S3Y!s_$U!x#02yO2S3ZO2S3!zv$S3\!tX$8l!tX8i!st,]!tX-!#}p'V!tX2^!yu'G!sB-S3_!s_$!s7&Q!tM%`!tM%a!tM$:9p!z`4Gg01;FS3b!t2+!tO+!s:'g01<SS3c!tT0g01=`!#3M&EQ!sD'!wD&d!s='b!s=-!t&&!um'!sw-1I!sg-!{a%o!#<?,!sU%!tp-!xj'!t,+3HO2!t2&!s$'g01>:!uf6Q!#oC'2S3eQ1I!s7+!z@$rO1S3fO2S3g!sj$?J!vR9@YS3h!t`,KQ!s4'Q!$QZ&1Ah!sa2!sd,C8S3i!sd0i!sd0!sU2DES3j!sU0j!sU5!sR&ERS3k!sR0k!sR0!tk&F`!tk,g01H1S3lg01HM!s=0I[S3m!~P,3M!s<$Ji!uO-3m!}9-R!sF$L7!uo/!{J%!|@-nQ3m!|v7!$WZ&1ME!sf5!{N-o!sf$!|+5!sf+NS!tn1!y=,!z1+g01Oa!ua0Q0S3pQ2M!s%$!#6\&3DO2S3qQ3EO2S3r!{|$D!s4&s!v604g01R2!tF/pQ3rQ3s!v<04g01SA!sL/n!sO,!v154!uI+TP!s[/o!s[-!u~4!s[,U_!t^7!v+54g01Vn!sR1!uR-!u84X=!sR=!u;6g01YL!sX>!u85g01Z[!sX=!u89[jp!vv3!u/-!v|@]!#5o-!v|%!sa0!w&>^H!tv2!s^-!tv9_W!sX1!tg4!v0:`fp!uV3!sa5!tA6!ty+b5p!u\3!t84!sg@c!#@p/I!#@=511Q1n!#=C$tO2S3u!|i$d!#>N/IQ3SQ3r!s@$edp,1vQ1Sp+01cp+01bp+01aO3p+01_p+01Z!us$g2!s7$O1g01hE!s[-d!s`,O3S3vp+01`p+01[!s^$iR!s7$!w]+g01jb!yc-!#9K'S3wg01kmg01mHS3xQ3!uO$!$d;%O2!st$n]!tH-e!tM,O3S3y!u/$p+01\!sR$olS3zQ2!u?$aQ2uQ1PQ2J!#@t02Q!#}]${O1S3!#}:%g0210S3}Q1Eg022CS3~Q3xQ3y!sE$2O7g023\!tV-f!t[,O3S40p!vd']O4Q!tQ+b!#BJA34!#~_/2!t}91`O1S4!sM+Q!tu'4kQ3xQ40!tr-6D!tr-g!tw,O3S4!x;$!w{$^!tr/c!trB11Q!$+d+!tw+3@Q2L!sT-!$'t-p!sT1!t~+7TS43!u%$2!u%-8n!u%-h!u-,!zL%!xY$_O4g02:<S44Q3dO1S45!u6,e!#@~,!#JT%!#L8&!#@m'!tP':UQ3x!t9&i!t>,O3S46!ta'!}/'2<0!tg$46p!xY'`!vV/e!~g-!tF2!~w,!tF&==S47g02>WS48Q!t:,g02?l!uu-j!tg,O3S49p!x/'a!tH/f!#3H,!tH3jg02A:S4:Q49!wC0BOQ48!s;&!tI&Cj!tI-k!tN,O3S4;p!wO'b!wC$E!#?D$+01g!sn$;O1O3g02F!z//l!so,!x+%!v}$c!sg$GQ!sg'hO2g02Ha!s_-m!sd,O3S4<p!u}'d!sb$J0S4=!us&iQ1hQ3qQ1LQ!}s$2!ur$!s%+LO1S4>O1S4?O1S4@O1S4Ag02K3S4BQ4:Q4<!ux$5g02LK!tQ-n!tV,!u2%!v&$e!tN$M[S4C!s:$!#=d$!up$N`!sd-o!si,!sd%!u|$fO4Q!s_%k!#@E/3g02P0!se,20!sj,!se%!v&$g!se+l!#>L/3g02Q@!se-1!sj,!se%!u>$h!se+!#C?63g02RP!sk-2!sp,!sk%!uE$iO4Q45!sn&o!#:G53!|>%!sR$Q1T!#<>,!t8&!s}$!#Xz%!#J%$0!t=$O1!#J>-!|o$!s;-!#K3$h!sS,!sH1!#?4&!s}-!ww$!s}4l!s}9!sS+!sH1V!s}0B!|H%S`S4D!sU+!tH1!t6%!si'Q4B!ss-I!s5,!#GV,!tl+2M!sF/!tT/!u?2!uB+w!s>-K!s5,Q1Q!#KU/Q1q!sO1!s5'!#>p&!sn,!s$9!#\i<p+023Q28!sg$!#\o=!sF&!#\r+p+024O!#\u8!sB0!#\x4!sE&!#\{5!s@$p+026!#\~4!z$-4!z$75!z$:5!z$+5!z$B5!z$75!z$:5!xR+5!z$;Q!y{%5!y{@5!y{+5!y{15!y{B!tO4!u:2!y{15!y{15!y{<5!y{15!y{25!y{>!wW26!wW:6!wW+6!wWB6!wW76!wW:6!v-+6!wWB6!wW@6!wW+6!wW16!wWB!tO4!u:2!wW16!wW16!wW<6!wW16!wW26!wW;!~RA7!~R&6!~RB6!~R38O!~R=!sB+!~R98!~R<!tY$:!~R:!yB%8!yd:9!yd+9!ydB9!yd79!yd:9!x;+9!ydB9!yd@9!yd+9!yd19!ydB!tO4!u:2!yd19!yd19!yd<9!yd19!yd29!yd<!w@5:!w@+:!w@B:!w@7:!w@::!uo+:!w@B:!w@@:!w@+:!w@1:!w@B!tO4!u:2!w@1:!w@1:!w@<:!w@1:!w@2:!w@9!}|A;!}|&:!}|B:!}|3!%%+&!}|7!sB+!}|9<!}|<<p+02>!#sP7!yM-<!yM+<!yMB=!yM7=!yM:=!w|+=!yMB=!yM@=!yM+=!yM1=!yMB!tO4!u:2!yM1=!yM1=!yM<=!yM1=!yM2=!yM:!vi2>!vi7>!vi:>!u@+>!viB>!vi@>!vi+>!vi1>!viB!tO4!u:2!vi1>!vi1>!vi<>!vi1>!vi2>!vi7!}6A?!}6&>!}6B>!}63!%&W:!sB0!}69@!}6<@p+02B!#<4:j!t&+!xv3A!xv:A!wM+A!xvBA!xv@A!xv+A!xv1A!xvB!tO4j!t}1!xv1A!xv1A!xv<A!xv1A!xv2A!xv8!vR2B!vR:B!u%+B!vRBB!vR@B!vR+B!vR1B!vRB!tO4j!t}1!vR1B!vR1B!vR<B!vR1B!vR2B!vR5!|HAC!|H&B!|HBB!|H3!%+`:!sB0!|H9D!|H<!wW$F!|H;l!t&+!x_6E!w6+E!x_BE!x_@E!x_+E!x_1E!x_B!tO4j!s2-!x_4E!x_1E!x_<E!x_1E!x_2E!x_6!v;5F!tj+F!v;BF!v;@F!v;+F!v;1F!v;B!tO4j!s2-!v;4F!v;1F!v;<F!v;1F!v;2F!v;3!{rAG!{r&F!{rBF!{r3!%-o:!sB0!{r9H!{r<Hp+02J!#CL<!va%H!vw+H!xHBI!xH@I!xH+I!xH1I!xHBI!tO+I!xH-I!xH:I!xH1I!xH<I!xH1I!xH2I!xH4!ud2J!ud@J!ud+J!ud1J!udBJ!ud+J!ud-J!ud:J!ud1J!ud<J!ud1J!ud2J!ud1!{+AK!{+&J!{+BJ!{+3!%14:!sB0!{+9L!{+<Lp+02N!{+:!wq%L!wq@M!wq+M!wq1M!wqBM!wq+M!wq-M!wq:M!wq1M!wq<M!wq1M!wq2M!wq2!uD2N!uD+N!uD1N!uDBN!uD+N!uD-N!uD:N!uD1N!uD<N!uD1N!uD2N!uD/!z5AO!z5&N!z5BN!z53P!z5>P!z5AP!z5<Pp+02R!z55!wQ-P!wQ+P!wQ1P!wQBQ!wQ+Q!wQ-Q!wQ:Q!wQ1Q!wQ<Q!wQ1Q!wQ2Q!wQ0!ta2R!ta+R!ta-R!ta:R!ta1R!ta<R!ta1R!ta2R!ta,!y2AS!y2&R!y2BR!y23T!y2>T!y2AT!y2<Tp+02!%565!vn-T!vn+T!vn-T!vn:U!vn1U!vn<U!vn1U!vn2U!vn-!t45V!t41V!t4<V!t41V!t42V!t4'!wzAW!wz&V!wzBV!wz3X!wz>X!wzAX!wz<Xp+02Z!~-;!vA'X!vA1X!vA<Y!vA1Y!vA2Y!vA'g02U7!s>,Z!sw$g02U^S4Eg02V>S4FO1g02VjS4GQ!s3&WJS4HQ1E!s3%hS4I!s3'XFS4Jg02XjS4K!s;'YUS4Lg02Z4S4MQ4Mg02ZTS4Ng02[4S4O!#{s$[_S4PQ1E!$Sr+S4Qg02\BS4RQ!sA&PO2S4SO4g02\iS4TO7g02]IQ!t;&Q4NO2S4Ug02]kf0f2g02^]S4VQ1CQ1DO2S4WQ1BQ1Cg02_7f0f!v[$DO3dg02_c!t2$Gf1O3O4S4Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!w7$!$V=&PO2f0i247__arith!sI$4Q4E!vc$Q!vk&Q!vf&Q!va&Q4J!uB,LQ!vM$Q4NQ!vC$!u{'GO2S4Yg02`BS4Z!s<'QO2S4[O4Q4TO7Q4UQ4X!u-%!tz%!tq'!y<%!sS$\f0!td%O5!yk,!xr%!yT&!yJ-[!yi%R!$HF+2`iS4]!sH4!$I6$!wo$^!z|0\!sF/!t$-!%-S$!s}&!s+%!s^'!sl$_Q3lg02aQS4`!s\,^O1f1O3pB0000i252Ha!|G$5Q!sW$!sh'O!sX0!t60!sR$!u6%!v,$aQ4^Q4\!tp'RO2S4b!td/S4c!t'&!tW&Q!tP,!tJ%S4d!tM1R!t>1S4e!wr$E!{Y%b5S4fQ4Fg02bUS4gg02cAS4h!sD%cjS4i!xe$>O2S4jQ!s?$Q!s:%2KO2!s1'IO2S4kO3O3g02dSS4lO2!z#'O3Q!}n,e?S4m!t'%e]S4nQ1Ef2O2S4of1Q!s5%3O2S4pO4Q!~2,f;S4q!zT9!s=:!{&>g02f_S4r!uz$2!~G+sQ4RQ!z|+S4tg02gBS4uQ4M!{|D!ss%1!ss+vQ4Rg02gdS4w!sG$SQ1<O3S4x!t-&O8Q!t$+!u98g02hGS4y!uUTQ4YQ4Z!ta'!vk$z!uK+{!saBz!u{$v!ts'7!tsBQ!tn^s!#3-'t!t6/!sw:!u/I!v|'S4|O7S4}O8O8O8!#48:i264__x!%sg$6i274__x!#;B$7i284__x3!s4$8!|@+Q1Kf!#4K$S4~Q1Kf3!}\%5!#3<'!#;L%f1O2S51!sV$f3!#;g/!{G$52!sd&!#<''52Q50!#420!}n-6!s+$7!s+$8f0!#3\/`!#5+$!s2'!#<`%`O1f5f6f7O6!#6a$i296__sat!#6q$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>'2Z!#>'0ZO!$]&+2hkp+02Y!$=[,!#6q$!$LX'fhO6Q!$@q&2YQ!$H`12OO1S5!vR$4Q4A!$M7+5g02j:S55!w^$!s<&!x{$!sr'[Q!sY$f0O5i2>1z!x;$>f0Q1Gp+02X!tF/Z!sR%Q1G!t#%V!sg%!u+2_!u+,j!sd/[!u+03HO2S56Q2LQ1J!s]$!t}&kep+02\Q56!s?&`O1f0O4!so,!sB$!#CX'!sJ'!sc$m9!vV%!ta2a!ta,l!ta/]!vg33{O1S57O2S58!u`$N!se$!t+&nIQ1Yp+02bO1Q1[Q!#<E-!yw%!#<:1a!#<:9b!#<:5!#:Q/!sL$c!#<&-!#;|Ac!#;|4g02o0S59!$^v,!w:$:!se&!$oN-!s7$!sE%;!s4'I!to1S5<Q59!uw&e!uw$!s`+!s;+!s8,[O2S5=!s4'X!sI&g!s^&!ur3!vg$3FO2S5>!vc,3F!v\+3G!t\3?!vP03F!#={35@!vL0!sh0!sF$A!x/'ZO2S5B!x'-Z!w|,!u>$C!tI1D!ws1Z!tI5E!sH&5=!tA1F!ua'tO2S5G!ua-t!ua,u!ua3H!ua1t!t>5I!ua1u!ua3JQ4aQ4cQ4dQ4e!tR&2yO2S5K!tR,2y!tR,Z!tR3L!tR02y!tR5M!tR1Z!tR3NQ59!~^3O!tI'!s=&O2S5PQ!zB,T!tU3Q!sk$!$uB/5R!sk'!$v<+5S!x9'M!{E,N!ss3T!#I^aYQ4RQ!#@K+0Q1:O1O3S5U!#IVB5C!#IK&i2?7__sat65!s7$?i2@!s7&!#:2$@i2A!s7&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%7!t4%Di2E!s7&!tV%Ei2F!s7&!ta%Fi2G!s7&!#:i$Gi2H!s7&4!s7$Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7%8!tx%N!#eQ%!#3=0!#6n$O2S5V!za%5V!#3M%g02oag030DS5Wg030bS5Xg031?S5Y!sd&cO!$]M1!&7K$5ZO1S5[O1S5\O2Q1GO2O1S5]Q5WQ5XQ5Y!#9R%cO1Q3@!sH-^p+02^!#oA+CQ5]Q!&HD%!s4$^!s4$!#@]%!s9%!sy+!t`$dO1Q!tC-!sc0!tK1d!tK1!sP%!#Y$?c!#Y$%b!#Y$Ab!#Y$2dO!#Y$<!sB+!#Y$8d!#Y$;dp+02f!#k?7!v44f!v4Lg!v471C!w6/f0!sh0f1g031]S5_!$W7&S5`!sA&0Q5_!t8-f1!s`&S5a!sQ%Q5a!sQ&2Q!sg,g032=f0O1f1n20010!s#$12!s-%0i2O1b!ui$OS5b!t%$`pB1!s5$cf0!up0i!up/S5d!#X>$!t^%d!tl&!#H%$!uW+Xf1f0O!t^%Q44!#o1$f2f1O3!&P6&S5e!s@,1!wJ$1!se,2f1!se&S5f!u^'f!sW,3f2!sq,g032^!t@%!ud;P1y!ud$Pi2Q1x!s1$QS5g!u/&5e!ur$P!s+$QS5hf0!uu,k!uu&S5i!#Zv%!tU+Q!s9$!u0$5bQ!vW/!xw$m!xw/S5jf5!vW,j!v:%5gQ!t<+!sZ$o!sZ&S5k!t<5k!t<&g033?S5l!s;$!tv&30!wm+E!vF,0!sX&!#G_%4!sU$X!sX-1[O2!uU&mg033]!st0!#Ds/n!#Ds6o!#Ds830!#DsF31!#DsL31!#<&$n!#=P0Q5:Q!#D&,33!#D&533!ts$!#Cw335!#7`'o!ty25>Q5?Q5@Q5AQ5BQ5DQ5EQ5FQ5GQ5HQ5IQ!#@C15KQ5LQ5MQ5NQ5OQ5QQ5RQ!#=YF!#T,\P!xl$!x$$p!#=h'!s^?5pQ4RQ!#>='!#`o>!#;&&!yf%KQ5\!#:p%!#>W&!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#Q8$I!s+$J!s+$K!s+$L!s+$M!s+$NO3O6!{_-m!{_,53S5qg035TS5rg036]S5s!#MH%mg037dS5t!zm$g038iS5u!vR$fQ1EQ2S!s/'!#Co&!s5&j!s51n!s50!$I7$o!s6,i!sE1j!sE2l!s62q!s62w!s61!#p\$!sF-~!t[10!sE2!z{'1!{P'!s>&J!s;'!s6&N!s6+E!y$$O3!s$Ag039FS5v!s0$:NS5!}~%!sl%2g03;]S5xO4S5yO3S5zg03<bS5{g03=kS5|Q2H!s%l4AO1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GQ53Q4Ag03?4S6HQ1GO1O4S6IQ4fQ!z8$@=S6JQ1Dg03AFS6KQ!sL&Q!sT-L!sT%Q6JQ5_Q6Kg03B8S6MQ!vNJ!tZ%NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZQ6HQ5\O1O2S6[!tj/\!tj&5{Q6GQ3!tA%IO1!tj&!se%]O1S6^O4S6_!uA,!uj$CAQ6MQ6^Q6HQ3@!t-%`!t-/a!t-057Q4A!t%'!s|$bO1S6cO4S6dQ4EQ5rO1O3S6eO3S6fO3S6gO3S6hO3S6ig03D3S6j!~G'!#[2'Q1GfBQ!#;Q$1G!s+$!$7c$Gf0O!#a3$>!#:d/o!tx%k!#:g1!#:O$!#:g%!#9[/000S6l!#:[52!#:[4S6m!#:^;2!#XS4S6n!#:^24!#:1&6o!#:a/4!#:a96!sV+p!u&3q!#:d~!#:d0!#:M@g03E>S6rQ4Y!#saC!x'&Q1GO3!#9c~!#9c-!vl$!ws&g03EeS6sQ1Mg03FBS6t!#4<$6uO2S6vO2S6wO2g03FbS6xQ1GQ6wg03GES6y!#P',GO2S6z!yf&6wO2S6{!#N2$!s<+!y3%!t9$!#V&$6|O2S6}O2S6~!t1$H0S70Q6zQ6{!s+$~g03HYS71!s4$zQ4Vp-0Q6zO2O3g03I?S72!v^$E!t1$Ef!zU%Q!s4%Q1Eg03IdS73!#iL$0O2!#DH%P!#G8%74!u3%Q4V!wN%O2S75Q6wQ6}g03JBS76!t/'!s%/O!t;0!s19O!sS&!t%$g03JhS77!te+KKS78Q1O!te&4O2i2R1m!sc$Ri2S1n!s1$SS79!|a$P!tq'PO2S7:Q6vQ6|Q!tl86s!tlE!sJ$!tl+Q!tg'Q78Q6s!tb,!t]%!tX';!x$%!tX'MO2S7<Q6u!yR%KoS7=g03LTS7>!t\-tQ6t!tT:7>!sr&6tf0O1!t>&QS7?Q4AQ1MQ7<O<OBOBS7@O<O6Q6kQ6lQ6mQ!#3O'6oQ!~Wh!#61$!zP$7A!#6&+6|O2Q6~!#3o/7B!#5s/6|!#5l37C!#5l/6}!#5]17D!#GU~!#GU$Y!#GJG!#^t%x!#GJG6zQ4b!#G:~!#G:0i2T!#\|%!tX%Ti2U!s7&!tc%UO4O3O6O8Q2!va$1AO1S7EQ7!#TI'?Q7EO1S7Fg03M3S7G!#<>%nQ1dQ1hg03N4S7HQ!#Gh$oQ!#Gci30O!#Gc>!sE/l!s62q!s62w!s614B!sF2!#Gc5!sE/!#;}&2!#Gc62O!#Gc0!s6$E!#GcGQ5vO3Q!#GY$1!sb%2Q5xO4S7IQ6GO2S7JQ53O!sy$AO4g03O9Q7Ef0O2S7K!#[#%Eg03O[S7Lf0O1Q7HQ7I!#B/'2O3O2i2V2bs!|d$VO2eQ!#Lh+Q5yQ6IO4eQ5qQ5rQ5zQ6LQ6hQ75!#<C%7H!sJ$!su'S7MQ7MO3!sk4L!sk1\Q6gf0!#NJ+!sm&[O2!se$O1!sg4\!sg1_Q6fQ!#C@-!#uu1!#L7$!s0'f@!#CS&!sB,!#CZ'!wl'!#Ca,!#5X|!#4@$1E!#4C4nQ1Ef!va$N!#A9IzQ6rQ!$'L'!#3Z:!uI$6S7O!ui+f0!ua%1!s>$Pf0!uz&BO1O!sa%!#AS~!#AS+!wR,!#@B,6t!x7'O1S7QO2S7RO2S7SO2Q6x!s[-7SQ!#AR/!s?'O2S7TQ1K!sQ0O2S7!&Qb%!sC3!#Ag/!$=7'7VO2S7WO2S7XO2Q70Q7TQ7U!s+$XQ71!s/$T!#Ab%7TO2O3Q!#A]<74!zT7!#=y&!u0,Q7SQ7WQ!#AE^!#@X'7:Q7RQ7V!#@M_!#?t'7<Q7Q!$>B'7=Q!#?dK?!}O,!sd&!um&!w2,YO<S7ZOBOB!#?fd]!ur$V!#b2-7V!#NB'7W!#at=7V!#am?!sb0!sC$!~HY!~>/!$5UP!$4\H!$Ak$MO2!$4d&7[!$5`k!#xG'@O3!#@\'!$5a<!#4&$!t^$!$4T&0O2S7\Q1Kf0!#F[%]!}N%!$5+%!#pc%!w/-6!#4O'DO1p+03=O!t,%!#4T~B212N!s+$T!s+$!#A</!#A4-7FQ!#A#2Q7JQ3HO2O!%PR'O4Q!#<}+Q!#<x0^!#<s$!#<m;_!#;?0aQ6ef1!#<$3`!#<$<a!sg1!#Xe'!#<,/!$1q+!#4R$!s0'f?!#<$&N!#<$4N!#<$~!#<$87OQ!#:P$N!#:P~!#:P:!uz+6w!#:,%!s8-!#:,0N!#:,,^Q1K!sc2S7_!#:,%!sC3}O2S7`!#9j%^Q7_!s+$`Q71!s/$^!#9j&^!#9jE!x>5!#6{&!tm,!#T6$Q!#Ob~!x-$7AQ7BQ7CQ!#NV'!#5rX}!#4y+}!#4$I!#3v'RO2S7a!#3v0!$?8$!#3v2N!#3v,<!#3v~!#3vi57!#I|'!#3q<c!#3qAdO4eg03PX!#32$O2O6!s$,g03Q9S7b!sX/!#f:%IQ6iO3O4S7ceQ7cg03RA!si$!t,'nQ7IO3!sU'd!s/'!#fJ&!#g++!#gd&!#iY+I!#fD+!s$,S7df0O4Q!t\+nQ7IQ7dO4S7eeQ7eg03SPS7f!u}$=Q1]p+030Q2cO2S7g!&bz3!sD&eO2S7hQ2fO3S7i!sG6iO2S7jQ2kO3S7k!sG6mO2S7lQ2oO3S7m!sG6rO2S7nQ2vO3S7o!sG6zO2S7pQ2~O3S7q!sG531O2S7rQ3!u}$s!sG66O2S7tQ!&kW'!%hJ/!&j311Q4!%g~/!s$/S7uO1O3S7v!t36:O2S7wQ3<O3S7x!sG51!w0$y!tT$e!#3r&!st$z!sS6gO2S7{!{4&!''O,!#4S'!sa%|!sa6kO2S7}!sa$l!t60~!sS6pO2S80!sS$q!sS/81!sS6vO2S8!&md$w!sS0!yQ61}O2S84Q!&v33!u8185!sa6yO2S86Q!&w<&p!$#V,S87!s^%8Q3lO2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2p+02GQ7fQ7iQ8Fp+02C!s4$kQ8Ep+02?!s4$mQ8Dp+02;!s4$oQ8Cp+027!s4$qQ8Bp+023!s4$sQ8A!%cP$7fQ7vQ8@!%et$7fQ7xQ8?p+01g!s4$zQ8>p+02]!s4$|Q8=p+02Y!s4$~Q8<p+02UQ7fQ81Q8;p+02Q!s4$3Q8:p+02P!s4$5Q89p+02K!s4$8Q3lp+02LQ1bO4!s$A!wC,7gQ1dQ!#]&&30!#]&k1O!#]&?!sE-l!s62q!s62w!s61!#]&$!sF-!#]&6!sE,87Q!#\s-3O!#\s0!s6$!#\sT2!sb%!#\s%8GQ5|Q6EO1S8H!'#+&!w$+h!w$&8GQ6G!sD4j!sD,5|Q6NO1S8I!sL4l!sL1OO1S8J!sL4n!sL+g03SkS8KQ6GQ6HQ2tO1O2S8L!sY4p!tk-HQ2}O1S8M!sL4r!sL032O1S8N!sL4t!sL07uO1S8O!sL4w!sr1;O1S8P!sL4y!ug1PO1S8Q!sL4{!sL,8K!sO$Q!#|O$6R!ug%R!sY4}!t#1SO1S8S!sL3!#5q$!sL,TO1S8T!sL42!sL1UO1S8U!sL44!ts4W!ts&X!ts%V!sY46!vB-Z!sD&3lO2!s$AS8WeQ8Weg03U4Q8G!~/%4fg03V=S8X!#d0$V]S8YO2S8Zg03WfS8[!|5$YQ1PQ8HO4Q4fQ8ZQ!s=,MQ6G!s=52hQ8I!s=6lQ8J!s=6qQ8L!s=6yQ8M!s=530Q8N!s=65Q8O!s=69Q8P!u-6aQ8Q!s=6fQ8R!s=6!#Z1%8S!sB6oQ8T!s=6uQ8U!s=6|Q8V!s=6xQ6ZO4Q4EQ8ZO!#3sCS8\O3S8]eQ8]Q7f!y2$IQ1GQ2SO2S8^Q1K!'[$&2!s%~!s%h5[!#B-18_!s71!s$3S8`O1S8a!sLA!s$CS8bO1S8cO2S8dO!%#v&5P!vY$!#:o&!sE%eO2S8f!sH'S!sH$j!sH0gO2S8h!sH&3e!sH$!&DS,2:O1S8iO2S8jO2S8!#G9$!#Rb'ep!$,x&S8lQ1K!s8,Q1LQ!ud%mO2S8nO2S8o!sc1!&DD'S8p!sb$i!th0qO2S8r!sY1j!t>-s!sZ$!s8'Q!t6%tO2S8u!s[1l!s[-v!s[$l!s[1wO2S8x!s[1q!s[-y!s[$q!uP-12Q8b!wR%zO2S8{O2S8|!sh1!$14+S8}!sh$!s8'!$lv$8~O2S90!s[0!#>B$!s[%91Q1K!s8,!tz%92O2S93!t81!&OE+94!t7$~!vg/95O2S96!sY0!#?3$!t6&7!xc$0!t618O2S99!t61X!$3329:O2S9;Q1KQ9:!x`$aO1S9<O2S9=O2S9>!sg1J!sd&O2S9?Q!#kk'!sv$MO2S9@O2S9A!s[1N!s[-BQ!#YA'4O1Q!wC$9CO2S9D!#Gf$9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9!t=$NO2S9OO2S9PO2S9QO2S9RO2Q7fQ8^Q8d!$7h-!vL'S!$7h2!$I\$1!$KQ3!%}4$!$5s09T!$7w55!$7w59U!$7w;5O!$7w49V!$7w27!wj+W!sj'!s>'!$7w79!sV+X!u&3Y!#`jjp-0Q!#jMo!$}C?3XFS9ZQ1EQ!s+%!%0p+!#8+F1Q!'pA$!#7';9[O2!sz&2RO2S9\O3!t27t!sX,]O2S9^O3S9_Q4Z!#x#+S9`g03XiS9a!uG7f3O6S9bO7S9cQ!%#=HYQ4Zg03YMS9d!s7$zQ9\O3S9eO!%#,+!#_>>i2W4__p!$7M$W!x#&!}J&hQ1hQ9[!um$Q!uK%ff0O2S9gf!|1$h!#3l&Mf1!v;&i!#_g0!s+$Wf0Q3!&a@+p+022O!$e?$!#fk~!#fk$9SQ9TQ9UQ!|I+9WQ!{Qp!{Ts9b!$46X!#r610Q2{O1O3S9j!z=+kQ!z8:4O6S9lO7O7S9m!z:I9e!#tR+!#9v$n!z2J!z&%i2X4__p!#cJ$X!vf,1Hf!#Zb$Kf0!&aS$9of!#J=$9pQ1KQ9i!t>$!y}5!s+$Xf0Q3JQ1IQ9f!$x4,S9q!z?2!z9%!$Vh~!$Vh$4Q7fQ8fQ9RQ7fQ5PQ8e!zS~!zS'!#6~~!#6~/!$:q&!#5:+rQ!#4r$s!y^,{!y%IS9t!#40,K!#y[&9u!#3u$vQ51!xd5S9wf0Q3V!#G9'p!&BC%B!#3f~!#3f~!#3f~!#3f\!#<K%z!~Q&3RO2O3S9xQ4RQ!#3i,yQ!#3N&z!#:bIz!sh$!#3C&S9!yCJ!#3><Q1hf0!to$!#3F%|!#3F&}!#s/$!#4]$~!#3H>UQ3Q!yh2!#37~!#374hQ9QQ7fQ5SQ8g!y|~!y|$Q9tQ!|U%P!#PF'p!&Jx$!tc$!|U~!|U~!|U~!|UmMO2S:0O3S:1!|X0!|U&!|R+!{}l!&{D&!{z%Q!{mAOQ3L!y$2!{m~!{m6kQ9PQ7fQ3eQ8j!#;~~!#;~w{Q9b!$6p-!#;NJ:2!#;N+7\!$zJ$!#;A6:3f0Q3g!#Zh'p!&YW%B!}j~!}j~!}j4!}gt!#:#B!$uN&3f!$;{'!x-/!$<bJ8i!se,!}lI!}c/If0!tO%2!#:M%!#Mk;e!xh~!xh>!}R&oQ9O!s/$lQ8nfi!#7j~!#7j+!s%2!vT$!s%44fQ4FQ4g!%VM/4?O2S:4!s:'!%Vj1LO2Q!%V_$S:5O3Q!%V_0S:6!$N^+m!s]$!s+/!$\5$f7!s6'nQ1Ef6O2S:7f5!sE'O4S:8O4S:9f7!s:,f!sw?4!sq&7O2S::O4f2!s_-7Q4pO4S:;O4S:<!#IQz!%U?&34!$Du+:=!#PV:9O6S:>O7S:?!%U0C!#;lE!tH%8O2S:@Q4zO3Q6r!%Vw&sO2S:A!#;t&!t;_!u]%:@!srK!#3e9!v09:O6S:B!s[R;O6S:C!s[R<O6S:D!uaA:A!#U{3x!{F%E!#5E'!%Z5~R!x+'_!yd-F!uH;=O6S:GO7S:H!t_~!t_$2:!t_-I!t_;>O6S:JO7S:K!t_w!#ae%!v@%!|~/L!t_;?O6S:MO7S:N!#:DUm!t1-O!%]a$S:P!s,%Q!%]o>!#:Y,7!s+$8i2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x!sV%[i2\4__x!s^%\!#F3-i2]4__p!t+%]i2^4__p!sx%^i2_4__p!sx%_i2`4__p!sx%`i2a4__p!sx%a!#8uM!#n:&!#7Q$R!#6e$SQ1!$LB$hf6f1O2f5O!%mi%!sF%TQ1Hf;Q1Hf<Q1Hf=Q1Kf7Q3Z!$$S&!#Wb+!sU$Uf?O2S:VQ1HQ:UfAO2S:!'B:$IQ9ff7O2fCO2S:X!sn%8m!#k\0!s+5S:Y!s;2!%`K1!s+$Y!s+$Z!s+$[!s+$\!#IR-!s+$]!s+$^!s+$_!s+$!%BB$a!#f-$3PQ3VQ3YQ3XQ3W!#u/+C!#u/&:Z!s8-!#s^$!sB$!&1~%!#zB+!#z%'!'0++e!sT&fZfvf~p!&wG%!%3S$!#`/%!#@'$!#@[~!#@[-rQ9N!s/$pQ8q!#Sv~!#Sv0a!#{T'p!&z>%B!#Sv~!#Sv~!#Sv4!}8F!#C2:AO2!s71@!s7+!#CI/k!$,F&Q!%rp8!#B;6!#BA/8Q::O4f8!#C+-[f8!sL4!s6%:7!sP/O4!#CFI8O2O4S:\f2!s7&5O2S:]!tF%pO4O4!#CEY:=Q:BO7S:^!#;gw!#;a$pO2S:!#:9-tO2S:`!#Ae'!#?W?`!s^-zO2S:a!#Mn5!#C;\_!#:_'b!uxZ!#BF<!#ZfH:aO3!#ZX0!#H9\!v;+Q:D!#BgH!#APD!#@9D!#>z,9{!#>E$!s$'!#>?L!#>7$!#>/$!#>#$!#=w$i2b4__x!sF%b!#>,-!#=}$!#=u$!#=m$!#=e$!#3BM1HQ:Tf8O2S:c!#<B$f6f7O2Q1If7!|s%dO2Q!#=J$<!#^E+3!sK$!'Y'$!si$=!#=R%:VQ:WQ!#<{'c!#<{B!#<x]b!#<~F!#<x/`Q3]Q!#<c/!$2S$CO!&:H%!s0%V!#<mE!#9j%fZfbfn!'3U&!#<l~!#<lAuQ9M!s/$sQ8tfa!#VI~!#VIQ!#UO:!#UI':9O4f1Q:;!#7kD!#RshzQ:_!#Rh-2;O2S:e!#QtI!#5~\B!#6@T!#QECeQ4RQ!#Q2'S:f!#5L1:PO8S:g!#4;j!#4,GB!#JdQ!#JP-1f6!#JP%!#Ht~!#Ht$S:h!~}0_Q3^!#3$3!~vRj!#He+j!~w~!~wMxQ9L!s/$vQ8wf]!~w~!~wS!~z=!#Dn7:8!#D\5!#D@$!#``'!#D;J!#CtyzQ4ZQ!#C^O!#3|'!#CSa!#50$:_!#`r'!#4}~!#4}%!#4c?!s@:GQ!#4P3!tDRFQ:J!sd]IQ:M!sd]!#\4;@O6!#6r-O!#D20!#6wkb!#6}w1EQ!#D''1f7O2Q:dO!'ow'hf7f2O2f6!#Zc'8O2!#ZV%Hf>Q1Hf?Q1Kf8!#Z`78O2S:ifA!#DV%ifC!sD&IQ9ff8O2fE!#q[$8!#ZWE!#D`~!#D`+!#8j$!#8gD!#Di,j!#8qOl!#8q+bfjfr!#8s7!#87$!#8s~!#8s-|Q9!$lq$yQ8{!#ZZ~RQ5TQ:2Q:3f0Q!$UB'!vY$!$N7,C!$N7$!sD,fY!#}&~!#}&~!#}&~!#}&&|O!#|PVz!#|PQS:j!#|S-!%+&$Kf!$Ur$!}E4WS:kf!&Si'!x6'!xB0X!#|\~!#|\490Q9J!{K$}Q8~!{K~!{K1!#3:-fZ!$,1~!$,1~!$,1~!$,1J!&Tj-:l!#<^-l!$+RUKf0!&NY&4!$7$5!zz,!#4@+!x7~!x7<!zz&3Q9I!s/$1Q92!#I:~!#I:5!#>n5!#hA':5!$'n3m!#II2!#I8%!#fe@:7!$&{0S:nf6!sL23!#Ik&]f6!#gj0!#f}^!#CY98O6O7S:o!#JGw!#fL$nO2S:p!$]7/Q:>!#fUhp!#IuI!#H5=B!#H5_C!#H5^:D!sd/{!#Gqo!#Ge<!#GSD!#{5&5O2!#{9$!%8d$If5f1O2f8O2Q:R!#F|+!sI$r!,QC&:rf=!#F|-!sD$sf?!s[$!#Flo!#F`;!#FT-!&}A&!#F7/O2!#XL:!#FP=!sm+!#d<'!#FI/!#5h$!#w8~!#w8~!#w8=!y><!#5Z4!#4v/!#5-26Q:]!#X&/!#5R$!#WpH!#4OZ:>!#WsG!#WF5!#b+$!}>~B!#Q}+i2c4__p!sj%c!wIOqQ1Hf8!#R2$5!#QK%f:!$,Q-Kf6!#Qj1:rf>!s0+@!s0&sfB!#Fh$6!#QYN!}_b!s+$!#QA%!s+$c!#QG71I!}X-!}=+!}{4!#QLE!}z0!#QH7!}S%!#A#~!#A#-6Q9H!s/$4Q95!$+|~!$+|0\!$}i'p!+#U%B!$+|~!$+|~!$+|S!#C@C!#Bq,:]f3!#Ba0!#4W~!#BBV!$[,+!#BK$mO2S:t!$#Pg!$QW$@O2S:uQ4ZQ:t!#CD'B!#cccC!#BT_D!#BT_G!sd-!$$W-!#8:~!$$?K!#7x'!$#j&1f5!$#j,1IQ3@f5O2f9!#bc25O2S:!,m&':v!#Be05O2f?!#80$5!$$?H!#8&g!#7v/[Q3W!#7Z1!$=ZF!#4Y%fZ!$=U7!#BV~!#BV,!#7W%9Q9G!s/$7Q98fm!$#g~!$#g\!$TTD!$#Hk@!#q>%!$S#3!$IOR!|a:!#|yMQ!#{-1!$E#&!z/1e!z9O!$EC'fZfvfz!$Dm~!$DmH9>Q9F!s/$;Q9=!#i9~!#i93!%7?&EO!%7?%:w!&3A$:wfR!#a#~!#a#~!#a#~!#a#L!&\z/!}M'!#iXJ9<!$g&^Kf0!&]i%!#i\$9<!$g&9!#a]$:w!x_~!x_7!{]&AQ9E!s/$?Q9@!{]~!{]5J!{Z+MO2!s5,p+03>!{\~!{\~!{\~!{\,!&+0/7[!zXU!&''$Kf!w?%!zQ>!wY+!we~!weA!zb&DQ3l!s/$BQ9C!zb~!zb5N!zb+RO2!s5,p+03=!zb~!zb~!zb5Q:jQ!#vj-N!xd-!ug~!ug=O4!%lnJ!#d}%g03Z0S:x!%lp%1!%lpk!&H~,!%lp6!sE-l!s62q!s62w!s61!%UB+!%lp=!sE,9:Q!%lp-4O!%lp0!s6$EQ1!%lpQ3!sb%!%lp%:yQ6EO2S:z!~}$Q:zQ8c!#Lv'!%TR&:xQ:yQ6FO2S:{!sO&{!sO>NO2S:|!sO&|!sO>OO2S:}!sO&}!$|n$!sO8PO2S:~!sO&~!$iy$!sO8QO2S;0!sO%;0!tI>RO2S;!%U0%;1!sx>SO2S;!#=g$Q;2!sO>TO2S;3!sO&3!$%a$!sO8UO2S;4!sO&4!']~-!sO2VO2S;5!sO&5!tI>WO2S;6!sO&6!ul>XO2S;7!sO&7!sx>YO2S;8!sO&8!#AL$!sO8]O2S;9!sO&9Q!-RB,!sO2bO2S;:!sO&:!v='!%m4E;;eQ;;eg03[5Q:yQ4fQ8X!&EU$O2S;<Q8[!&Ec%6EQ8cO4S;=Q4fQ!s@0F!s@&>!s@4N!s@&?!s@4OQ8iO4S;@!s@4PQ8mO4S;A!s@4Q!st&B!s@4R!sZ&C!s@4S!s@&D!s@4TQ8zO4S;E!s@4UQ1QO4S;F!s@4V!st&G!s@4W!tj&H!s@4X!sZ&I!s@4YQ9<O4S;J!s@4]Q1MO4S;K!s@4b!u+&LQ4EQ;<O1S;M!#4QBS;NO2S;OeQ;OQ7!#5=$!yW'!#4g$5p+036Q2If0O4S;P!y`&PQ1LQ5ZO1S;!|V$S;RpB112!,6V$!sl<!&Bu$!sq%S!sq&SQ1LQ8_O1S;T!sq%U!sq%S;V!stAJ!so%W!so&W!|>&S;X!sg'Y!%cF$;ZO2!%]T$\?!+m\$Q47p!%a+&f0O2Q;RepB!&MP$fQ;VQ;Z!sW%]T!sW&3~!tD$!sW,U!sW/YQ3l!sW%^i!t0'3!sW2X!sW'!#<`&!uT2g03`>S;[!#<I%3!#<Ik4!#<I@4!#<I14!#<I14!#<I14!#<I14!#<I@!sE,6pQ!#<I-6!#<I16!#<IX!x|%!#<I&;\!zj%3S;!#HJ$Q;]Q!zb%!z_9;[Q;\!zX-3S;^!s_&^Q!zP%!s_@J!sZ%_!sZ&_!zC&!sZ&!#6g&S;`eQ;`eg03aD!xO&2!xOl3!xOA3!xO23!xO23!xO23!xO23!xOA!sE,5o!xO05!xO25!xOY4!sb%!xO%Q!#5M12IQ;Q!s=6!&XJ%;T!sB6JQ9<O4Q!#5u'2S;aeQ;aQ7fg03bNS;!&@n%32Q;\Q8[g03cWS;cQ1Cg03d^S;d!'&D%3MO3S;eQ5_O4S;fO4S;gQ1HQ!sh3Q!sc$Q;dQ8HQ2T!%iC&1Q2!+wj$1S;hO3S;i!sp&jO4S;k!spA6GQ2D!tP&lQ1DO4S;mO4S;n!tPG2WO3S;o!s^&pO4S;q!s^EWQ!tv%r!s^&sO4S;t!#6d%uO2S;vO2S;w!%rM$!#7[%6O!'<p$!'_:-MO!'rZ$S;x!%rn/!%tA$;y!%rn25!%rn96!%rn5;z!%rn57!%rn5;{!%rn;7!%rn5;|!#Oz%!%rn'!%r>';}!sj'!s>'!%rn7!-kj&S;~!u&2<0!#XV~!#XVG!%az-!$9lD!%Sa2HO2!&]2+!#XwN9v!vD'hf!'Yc$!%HO:!%bT02O3S<!t'%!#Un~!#Un$;yQ;zQ;{Q!xr+;}Q!wzp!w}]!%a1I:1Q4Z!'pc,<2!%X2X9!{Q%!ws$!}|+<3!wy5!s+$!%`n82O4S<!w|%!#X1~!#X1'!#=J&1hQ7HQ;\!&wl$<5!z,&!#4L%<5!uH/6O2eg03eeS<7Q;\Q;eO2eQ1Cp-0g03fkS<8!#5r&fO3g03gHS<9!#6;,g03hMS<:!sL-S<;O4Q!sv%<;O2n!'QT&20101eQ;geQ7fQ;kQ;w!#6?+2UO2S<<!#6B&SQ;h!tt+=!zY~!zY'!zVZc!#3UT9e!%~;&TO2S<>O3S<?!zo+@!#3^Ph!xc,9i!sx&AO2S<B!#3e8!%{{04O3S<!z=%!za~!za%S<D!#3h~!#3hc!%zCJ!x21;hO2S<EO3!#3~1F!#3~Yp!{g&9i!{g/G!#4#>JQ!%z$14O4S<!wZ%!#4#~!#4#<8HO2S<I!zM&JO2S<K!#4,&I!uN/LO2e!#30%;i!#4$'Q!#3{+jO3Q!#3v/Q!#3q+jO3S<M!#3q+M!#3q5k!#3q$nQ;vQ!&Cy/EO2Q;xO!$0E&!#E:$2S<NQ1!+:G$3hjS<O!tH+2FQ2LO4!'bg$<PO2!#4A~!#4A_!#rH:r!s@<yQ9b!#zp0!$9;V!#Ag62DO2S<QO3S<R!|%+SQ<2!#{HSQ9u!s+$|f!$jh%H!#B/-!t6%!z+$UQ<3!#B::U!#B:2!t?$!#B7~!#B7$7fQ<NQ<P!yJ~!yJ$!yD4!$@_%!yI,!x0?<QQ4ZQ:0!$2>'!we9Q<N!'>>~!'>>-g03ijS<V!}<,EQ2L!#>K~!#>K`!#Jz+<S!#J=R<U!zr5Q!#Iq~!#Iq~!#Iq~!#Iq:!#4%$<RQ:uO3S<W!#=#/!#I|`Q<T!'o=%R!#3a6!#<y$Q!#Ib~!#Ib-Q6yg03k:S<X!#[I'2L!#IW%!&Yj%3@O2S<YQ72!#[V%<XQ6tQ1Ig03kTS<Z!'5O37YQ2LQ3@!&}[%!sg%[O<!#4b~!#4bd4!#4b$u!#4bCY!#4b~!#4b-O4Q1!+>k&2Eg03l6S<\Q1<f0O2S<!#f-%<!+:I$EQ6t!,Wj$<^O2S<_O2O2fwf1g03l`S<`!so+Q!sj%1O2S<aO2S<b!sm$aQ<_O2S<c!#;Y$!s<+!t'%3@!#eo%<dQ70Q<bQ<c!sJ3!''_,3@O1S<eO2S<fO2Q73Q<bO1!'+5@<aQ<a!yJ&!tg%gQ<_Q<f!'>g9h!'>gEh!sS&!'W@41h!'W@9<!uB$2!sZ'2EO2Q<^Q<e!'>MR!{i$<[O<!'>-$f0O4Q<!&T<07O!wL$i!#`L28!#`L99!#`L5<j!#`L5:!#`L5<k!#`L;:!#`L5<l!#`L2!/F{&S<m!sj'!s>'!#`L7>!sV+!'g92<o!~Rl!xN&!~X3!$ZC$of1!$v5,<p!#FoY!#@z@RQ!+NO0!#3k?sQ4RQ<W!$CA5!#GOVz!tIT9!'Z<+!$N#H!{V'!#GK$hf0!#GH%qf!za%f1Q1hQ<q!#3$'!sQ%f1!+-h$Kf2!#^:%!-$[%!#;:37f0!#4@%CO2S<r!#H#'fA!#G|~!#G|-i2d3Hx!#7|$dO2i2e2H!+-f$!#yy%O8!$7>2!#^>%!v&%sO2Q<6!#66%!#O]%Q!#OX,1dQ<sO1g03mGS<tQ2MQ3M!sb$O1!#Oo%O2O2e!#QV1;lO4!#Q~4m!#Q~=mO3S<u!#Q~+u!#Q~5n!#Q~$qQ;u!#Q~%!#^i$2X!'8r%!#8w&TQ2WO2S<v!uG52V!'Cy,!#Q~$w!#Q~~!#Q~y`!s@<k!#Q~%S<x!}XC<@!#[+O!vr%yO3S<z!#E-0!#Q~Tg!s+$o!#Q~$S<{!x;$BQ!#[='!t:%|!'>:5!#R#+J!#`T4}!tC$!#R&~!#R&+vQ<w!#R&~!#R&e>Q4ZQ<y!#DFCv!#DF~!#DF-Q!#Q}-U!#HM'!#dC~!#dC~!#dC6<?Q4QO3S<~!#N:f!#d8&<A!'Z,+!#N?A!#cz~!#cz,Q6yQ!#N:-!#6S%!#N?/!'\0+=0!#ND4Q!#N?9!s94!#N>~!#N>l4Q!|vC=0!#N>~!#N>0S=1!#NA,UQ!#N21UQ7QO2S=2O2O2fyf1Q!#M}+U!#L2$=3!#M9%=2O2S=4!#<M$!s<+!sl%!xP+O!sK$5Q70Q=3Q=4!sO4!#K3,!sZ&1S=6O2S=7!#M}$=3!#M}H<gQ=2Q=7!#Mr_<!tc$2U!#MA&UO2Q7QQ=6Q7Z!#Lc,=5Q<iQ<jQ<kQ!#Jt'<mQ!#I|~!s-$!#Igy?!#IgT~!#Igh!&u^$9eQ9^O3S=8!#IuTZQ1EQ=8!#?|&\!sp$!'ck,S=9!#J6WQ2Mf0!&u}$=:!#qd$=;!#JA/=;!{N1!|7'MQ9i!&w#$=<!#JR-Q=<!s~$R!sC$!|&'=!#J^8r!#@T'fAO3S=>!u#$!#3$~B2!'Wp&d!#V?%!#JJ6!#t[-2WO2S=?!#H4,!#H%61dQ<JO1Q!#JE$2W!vj$!#JE@o!#JE6p!#JE=pO3S=@!#JE'=@!#JE5q!#JE$t!$b~%!#uE+XO2Q<!$~d+!$:A$2S=A!#JE5Y!#JE2=B!#JE~!#JEa!#IbD!#teE<!&s2'=CQ<F!#ILQ!#I:$!w0%<|O2S=DQ<G!#@76Q!#Hu~!#Hu2=AQ=B!#Hu~!#Huey!wD$E!#>}CA!#Hu~!#Hu;!#Cj+!$3F~!$3Fi=C!$2XR=D!z`7!$2,~!$2,,!#Le~!#Le~!#Le5z!#Le$=E!#Leo|!#Le~!#LeW!#G~/X!#G~2X!#G~%F!#G~5X!#G~%G!#G~&FO2S=H!#G~%G!#GU,X!#G~2IQ70Q=GQ=!sO4!#Gi$J!#Gi%G!#GiLFQ=J!#GicXQ2X!#Gi&X!#Gi9I!#Gi~!#Gi~!#Gi8!#i/T=E!#Gi4!#F&Z=:!#Bk%K!#Ex0K!#Ex1!#ED6Q!#E2~!#E2O!#>d$=?O2Q<L!{f&A!#E#7=?!#E#';h!uq$!#E#@r!#E#6s!#E#=sO3S=L!#E#+L!#E#5te!${A/g03mg!st/!$oW$!sw$O2S=MQ;fQ4fQ=MQ;j!s/'m!s/'p!s/'sQ4EQ=M!$]x-S=NO4S=OeQ=Og03o1p,2fxQ23g040>!$_1&?Q!$^Y'Q4Eg041M!#YZ$PQ6?!sK$CQ1D!s/&5_!s8-EQ1C!t>'S=Q!s@$?Q8YO1g042SS=R!+Co'1!sC-Q=RQ6^!s95cO!$`4$!s9%!t#,SQ8\Q;NQ=!${N$!u-'!$c=]!$aV,!$c=6!sE-l!s62q!s62w!s61!$c=$!sF-!$c=6!sE-X!'N]1!s>'J!s;'!s6&N!s6+!wq'!s$AS=TQ5v!$cM%6!sc%2Q5xQ!-Dt&33Q29g043YQ6HQ2?O1S=UQ4fQ8YQ5|!#B~$!s4%6HQ!'M;5!-bI-6O!'M#6=V!si+8H!t$-K!s=+5|Q2L!s4/4>!s40?!s40@!t`,G!s~'S!s8'c!s8'KQ8H!uH$!,`P$!u9,P!uG0G!t%/63!s404!s405!s406!uJ,Q!s/'R!s/'P!sO-:!sO,L!s/'T!s/'!w/'8O!sX-!ud,8V!s=-A!s=,N!s=-C!s=,MQ4E!|@%3!s$aS=WQ4fg044cS=Xg045jS=Y!$eT%!#I'%g0471Q8T!+>n'fQ=XQ!sL&T!#IQ'!'gn&!sB%!$gV$2L!s=&EQ=X!~<,ZQ2HQ6b!uF%;<Q!$}c'!$}R'!$}A'!$}0'!$|w'!$|f'!$|U'!$|D'!$|3'!${z'!${i'!${X'!${G'!${6'!$z}';L!s/&!$l_-8zO!$l_;!sB8J!s=9K!s=9L!s=84>!s=9?!s=9@!s=9A!s=85}!s=9~!s=860!s=9!us962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9!x:96!x:96!x:96!x:96B!s=9C!s=9D!s=%!%'1D!s$c!tH$cQ;e!s/'i!s/'l!s/'o!s/'rQ4EQ;c!~|,[!sh%E!#AH%;cO2O1Q=[Q4fQ8X!s%'YQ1EO2S=\Q7>O2S=]Q8YO2S=^Q8[Q!s4$!s/$\Q7>Q8[!sV%!+x\$O4!+;I$6c!vA%!sYD3HO4!#`Z,6^!s^J53!t9+!+z:&Q4EQ=^!#7^'9S=_Q7dQ4VQ8Xg048:S=`Q4G!+:k$2S=a!t$$!s9+Q!sU$O4S=bO2Q1BQ=ag049DQ23Q!#CB$1DQ=QQ=Sg04:FQ27!#A~$g04;SQ1EQ=TO2Q=NO5Q!+;x&8Q=bO3dQ4WQ4VQ1=Q1dQ27O1S=cO2f4f3f2f1f0OL!,AU-g04<3S=d!%#C%5!%#Ck!%',,!#C+6!sE-l!s62q!s62w!s61!#C+$!sF-!#C+6!sE-!#C+&8!#C+68!sN,N!s6+!#C+H!%#R-7!sb%!%+{%=eg04=9Q=_O1S=ff0!+%m%6Q15O1S=g!$^P&4>>S=hf0g04?Fg04@OQ8\g04AXO2Q=!'>\$5_O3S=i!+&S%1]!,?}$S=j!+9I%7f1O2O!$pV%i2f1rpB112f!xJ%B\S=k!#Ke%4Q=eQ=_O4!,G9335!#E-%4!,G92!+'h$!uG$Ca!uG&lO2O1g04DdS=mQ=!%2J$g04El!sG&n!,Fb'!#Q7$i2g1!$E,$g!,zl1!z6+6!z6l7!z6A7!z627!z627!z627!z627!z6A!sE,9X!z#09!z#29!z#Y!wl$9!z#+oQ!yu,=gQ!y=+!y4+8!y4/!y/+Q!y&+5Q=o!y&:6!y&&5!y&:oQ!xx%Q=mQ=o!ss&!xi3!xd%!,NN?3!#LC&!-j9A3!-j923!-j9=3!-j9@3!-j9;!w$%!-j95!zn18!znl9!znA9!zn29!zn29!zn29!zn29!znA!sE,;~!zn0;!zn2;!znY:!sb%!zn'p!znC:!znB7Q=p!zn:8!y]&7!zn:p!zn/p!ss&!zn3!xS09!xSl:!xSA:!xS2:!xS2:!xS2:!xS2:!xSA!sE-X!$Qz1!xb0<!xb2<!xbY;!sb%!xb'qQ=ff1!xb51]f3!#c>$!xh$;!xhB8Q=q!xh:9!xh&8!xh11!xh'q!xh/!~]%!xh3!#4P@!-le%3!-leA3!-le23!-le=3!-le@3!-le;3<p+03!-le4!zu+;!zul<!zuA<!zu2<!zu2<!zu2<!zu2<!zuA!sE,<n!zf0>!zf2>!zfY=!sb%!%Cg%=ff3!zc86!zc->!zcB;!wI&<!wIl=!wIA=!wI2=!wI2=!wI2=!wI2=!wIA!sE-!#3@&?!#3@6?!wX2?!wXY>!sb%!#3@&r!~N:<!}E&;!}E1!+KI&=r!~N/r!sP%!~N3!xV57!xV-?!xVB<!xV&=!xVl>!xVA>!xV2>!xV2>!xV2>!xV2>!xVA>!xV5@!xV7@!xV2@!xVY?!sb%!xV's!xV:=!xV&<!xV15!xV's!xV/s!sP%!xV0!#7|@!-sS%3!-sSA3!-sS23!-sS=3!-sS@3!-sS;3@p+03!-sS4!zc29!zc-A!zcB?!zc&@!zclA!zcAA!zc2A!zc2A!zc2A!zc2A!zcAA!zc5C!zc7C!zc2C!zcY!&Kt%!zc't!zc:@!y\&?!y\18!zc't!zc/!wV$?!zc2!wz/@!wz&A!wzlB!wzAB!wz2B!wz2B!wz2B!wz2B!wzAB!wz5D!wz7D!wz2D!wzYC!sb%!wz'u!wz:A!wz&@!wz19!wz'u!wz/u!sP%!wz-!#3]@!-vh%3!-vhA3!-vh23!-vh=3!-vh@3!-vh;3Dp+03!-vh4!z/+B!z/&C!z/lD!z/AD!z/2D!z/2D!z/2D!z/2D!z/AD!z/5F!z/7F!z/2F!z/YE!sb%!#Dr&!z+8D!y#&C!y#1<!z+&!wF%D!wFlE!wFAE!wF2E!wF2E!wF2E!wF2E!wFAE!wF5G!wF7G!wF2G!wFYF!sb%!~O'v!}o/v!w;%!}o0!wb3E!wb&D!sH$S=w!we+!#j]$?O1S=x!}n0D!}n3F!}n>F!}nAF!}n5S=y!$;_'!t}%!tc3!yJ+E!yJlF!yJAF!yJ2F!yJ2F!yJ2F!yJ2F!yJAF!yJ5H!yJ7H!yJ2H!yJYG!sb%!yJ'zQ=U!yJ+zp!xP$=Z!yJ>F!yJ&E!~-1>Q!y?2E!y?3G!y?>G!y?AG!y?5!#C~$ef0O1Q=yg04G0S={Q16!-1O$6!-0t$!+p|$6f2O1!--`$!s6$EQ<\f3f2O2!s/%!tJ$S=|!sz%!sI,!-/%$!s/$0!tI$!ss%3O1!-/o$!sV%S=}Q=|!sB&4O1!-/@$!sB%g04GN!#t#%3f0!-/@8h2b!#:;$hi2i2b!+Vg$i!s+$SS=~Q!uM4=}pB112h!s+$i!s+$SS>0f0Q1<Q1^Q1<Q2?!0pN$>1Q=x!$E,&?O!'>s&<\Q1<Q>!uU%Q1<Q=xO2O3d!+:Y%=S>2!#HD&!su,Q3C!s2%O2dO3Q=xO3S>3Q5lQ1=Q=xQ1=!yD5H!yD&G!#3h$>4!yG+@f0!yF0G!yF3I!yF>I!yFAI!yF-S>5!yI+012Of1Q>1f0O6!t{5!//@%3!//@1?Q>1!ty0!//@23!//@=3!//@@3!//@5g04H2!#BA=I!tu&H!#BAAH!tu3J!tu>J!tuAJ!#BA;Jp+03L!#BA-f@Q7f!u,&!x_/Q2@Q!wS+!sd&Ip+03Kf@O3S>6Q=~Q!{,27!{,&7Q=c!{,'7!{,37!{,,c!{,28!{,17!{,-7!{,&cO3S>9Q55Q1=Q>7!{,8Jf0!w@&!w8/B!#5J2I!w83K!w8>K!w8AK!#5J6012OQ>2Q>3!t~'1!t~8KQ>7!u-$!},&:!u&+C!},2!//F23!//F=3!//F@3!//F-S>;!u+28Q>9!#33&c!u+8L!w+%K!w+1D!}53K!u%3M!u%>M!u%AM!w+;f3Q>7!#3,,!va/Q>1Q!uU+f0i2j4Hms!$Q/$j!z8%Q=xf0!-a+%=Q=c!s3-!,BG'!1L|$=VO1S><O3S>=!#:O&=Q1]f@!,B`$>>Q2dO3S>?!sD3iO2S>@Q1d!#>O%KO1O1S>AO3S>B!sS3mO2S>CQ2VO3S>D!sD21yO2S>E!sq$PO1S>FO3S>G!sj3eO2S>H!,Cy$>I!sj3!0Lf'_O!1++%>JO2S>KQ!,?V'!,c/$>LO3S>M!sf23=O2S>NQ3?O3S>O!sD3AO2S>PQ3BO3S>Q!th3rO2S>R!,DX$>S!sb36O2S>TQ!0VD'S>U!sI3:O2S>V!,C%$>W!sD,!1Rf&!u4+O3S>X!sF-!1Rb5!sR'2!sT%Y!sT-!1R:%!st0Z!sF-!1R9%!sF0[!w+0}O2S>\Q!,Ar7!tC-]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>!yn$dO2S>!xA$fO2S>gO2S>hO2S>!yn$jO2S>kO2g04HLS>!}m$!zo%!#HO'H!#HOkI!#HO@I!#HO1I!#HO1I!#HO1I!#HO1I!#HO@I!#HO4K!#HO6K!#HO1K!#HOX!sr&!#HO%>mg04HjS>nQ=WQ1kO2O2O1Q><!1cE$!,W&$=Q><O2S>oO6Q>=!#6C%><!y+$BQ1=f0Q><!#6h+oQ!1X%$kO2f0O6i2k1!$\a$kQ7fQ>?Q>k!sj&!#dy$H!13K$!st-2d!st'p+02_Q>>f8Q2!#<p$CQ=h!s2$fQ=gQ1k!s/&>J!s/&2i!s/'m!sJ'y!s/'!#3&'z!#3&%Q4EQ=g!v_1S>p!$#u$O6!t~$BQ>jQ!z@%!#5E$7HQ>mQ!vP%2i!vP'Af<Q2i!vP,A!sg$>B!ua'!#5}&L!#43$q!uf/!sC+!1J~%!vh&!sp&qO2!vp%2i!vp%!vk-DQ>i!tk'C!tk4m!tk&2Vf<Q2m!tk+2VO2S>rO6Q>D!tn&2V!wG0V!x=,r!tK&m!tK4GQ>h!tK'E!tK31y!v8'F!1hq$!v8+FO2S>sO6Q>G!yb'F!yb0F!tK,sQ2b!tD2IQ>g!yV3e!yV2f!yV/[Q>Hf8Q2e!yV-eQ!xT2MQ>f!uB'K!uB3>J!uB'Lf<Q>J!uB,L!xT%M!xT-lp!#FN%1S>t!xT3l!}p&!xT5t!xT'>J!w/4OQ>e!ui23=!ui13?!ui/;Q>Nf8Q3=!ui,3=!ui3QQ>d!s|3A!s|2B!s|/:Q>Pf8Q3A!s|-A!s|3SQ>c!we3r!we2v!s|/OQ>Rf8Q2r!we-r!s|3UQ>b!tz36!s|1!#<N'!t%,CQ>Tf8Q36!u#-6!t%3WQ>a!t%3:!u}2<!s|/?Q>Vf8Q3:!s|-:!s|3XQ>`!s|21c!u#4!#9v$J!x~/p!$=L$]f8Q1!#5H,1c!t03YQ>_!t03g!t05!#>Z3!1[\'!t>,1Q2^f8Q1g!t>-g!t>3ZQ>^!t>3p!t>5q!uH72iQ2`f8Q1p!t0-p!t03[Q>]!t03v!t05w!t08hQ2af8Q1v!t0-v!t0/!t#2}!vI8!#@`0!vI52cQ>\f8Q1}!t5-}!t5-O4!s$AQ>6eO4!#P0%!#H|%i2l4__rc!s4$l!t:$ji2m4Hinv!s4$m!%fe$n211100001012!#Zg%!sF$=i2n4Hfr!#ZZ$n!sTEo3H!1{\%o!sSC!s+$0!sL'0!sL-12Q000i2p1e!u0$pi2q4Hsok!s4$qi2r3Hfb!s3$ri2s3Hv!s3%si2t5Hpins!s5$ti2u4Hsc!%/8$ui2v3Hs!v&%vi2w3F1'!s3$wi2x2W!#LU$x!vW%!s2/i2y2F!sD%y!sD-!s2+0!sP$012y!uB+0!uh3i2z3Hon!sY$zi2{4Hflr!s4${i2|3C3!$w~$|i2}4C16!uE%}i2~3C1!#7V$~i303C48pB213!uH$30!-o7@[!#YE$2Z!#YE@2Z!-o72\!#Q,<!sB,!-o78\!#YE:!s'%^!#t`0ei317Rhold6!zu$31i325!s7$pB0132i335Rbits!s5$3!v~=!z=&345Routp!sU$4!sUE54!sU$B0135!zG7!sT163Rin!sS$6!sSE73Rp!}$$37!sSE84Rl!#m5$38!sTE94Rpt!sT%9!sTE:3Rnh!sS$:!sSE;4Rhv!t%%;!sTE<4Rnx!sT%<!sT?!|T$3=6Mmap_W!xX$=i3>!s6%P!s6$>i3?!s6%S!s6$?i3@!s6%Z!s6$@i3A!s6%f!s6$Ai3B5Mout!~-$3Bi3C3Mf!|a$3Ci3D3Mz!~c$3Di3E4M!xT$213Ei3F4Minp!s4$Fi3G4Mwi!}N$3Gi3H6Mcode!s`%Hi3I5Mwork!s5$Ii3J5Mle!#3c$3Ji3K3M!#3U$3Ki3L4Mrod!s4$Li3M3CS!}{$3Mi3N5Csp47!s5$Ni3O3CP!u{%Oi3P3CI!s3%Pi3Q3CI!v,%Qi3R3CS!s@%Ri3S3CS!s@%Si3T3CSI!s3$Ti3U3CZ!sM%Ui3V3CZO!s3$Vi3W3CZ!sM%Wi3X3CZ!vx%Xi3Y3Cf!sZ%Yi3Z3Cf!t%%Zi3[3Cf!sZ%[i3\3Cf!sZ%\i3]3Cf!wQ%]i3^3Co!sg%^i3_3Co!sg%_i3`3Co!sg%`i3a3Co!sg%ai3b3Co!sg%bi3c7Cnofas!w\%ci3d6Chook!vz%di3e5CTOT!#5>$ei3f6Cflush!s6$fi3g3CWB!s3$gi3h3CP!sP%hi3i3CI!s3%ii3j2C!tN%ji3k3CZ!tu%ki3l3Cs!xr%li3m4Cre!tX%mi3n2G4!{9$ni3o2G3!s2$o!#3RDp3G19!sS$p!#;mC3q3G2!t4%q!|uEr3G2!t$%r!sSEs3G31!sS$s!tUEt3G2!sS%t!sSEu3G1!sS%u!tUEv3G1!~x%v!sSEw3G25!sS$w!sSEx2G2!sR$x!#3yDy3G!%5<$3yi3z3G1!s`%z!uc+!x<<{3G!%5|$3{i3|3G2!s`%|!xvE}2G!vD%}!uBE~3G18!sS$~!sSD402G!xt$40!sRC!x:D412HF!sr$1!vcD422HJ!sR$2i432RI!s2$3i442HM!s2$4i453Hck!s3$5i463Hwr!s3$6i473Hhd!s3$!'Jt$zi481!s^%!'K#$g!s+$fi491c!s=$9i4:1s!s1$:o").
Qed.
  (** the memory at the crc32 call *)
  Definition exl_mb (M : word -> option byte) (h : Z) : word -> option byte :=
    wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 h)) (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 h))
      (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (h / 2 ^ 8)).
  Definition exl_crc2 (s : inflate_state) (h : Z) : Z := icrc32_upd (is_check s) [wrap8 h; wrap8 (Z.shiftr h 8)].

  (** the crc32 call, to its return at + 0xf48 *)
  Lemma exl_tc_crc : forall s c r R1 M,
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> ECALL r s R1 ->
    exists R2 mem3,
      msteps DPImg.psegs (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (exl_mb M (ir_hold r)) s6p_rom)
        (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
      /\ getr R2 10 = zw (exl_crc2 s (ir_hold r)) /\ getr R2 2 = zw (cv_sp v - 224)
      /\ getr R2 8 = zw (cv_S v) /\ getr R2 9 = zw (ir_left r) /\ getr R2 3 = getr (cv_R0 v) 3 /\ getr R2 4 = getr (cv_R0 v) 4
      /\ getr R2 22 = zw (cv_S v + 168) /\ getr R2 25 = zw A6P_JTAB /\ getr R2 20 = zw 16209
      /\ getr R2 18 = zw (ir_have r) /\ getr R2 19 = zw (cv_P0 v + ir_put r) /\ getr R2 23 = zw (ir_hold r) /\ getr R2 24 = zw (ir_bits r)
      /\ getr R2 27 = zw (cv_I0 v + ir_next r)
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof using C CRC ROMok.
    intros s c r R1 M Hck HM HRC RI HC.
    destruct HC as (A1 & A2 & A10 & A11 & A12 & Q25 & Q8 & Q3 & Q4 & Q21 & Q24 & Q19 & Q9 & Q18 & Q22 & Q23 & Q26).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r))).
    set (Mb := exl_mb M (ir_hold r)).
    set (L := wrap32 (ir_hold r)).
    assert (HMa : LMEM v (mkW (iset_length s L) c r) Ma)
      by abstract (unfold Ma; rewrite exl_le4_wrap32;
        apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity];
        apply (is6p_upd_length_h M (cv_S v) _ s L (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]).
    assert (HRCa : RETC v (mkW (iset_length s L) c r) Ma) by abstract (unfold Ma; retc_tower C HRC).
    assert (AGb : agree_out (HOLE v) Ma Mb)
      by abstract (unfold Mb, exl_mb; fold Ma; apply (hole_wbytes v C); [apply (hole_wbytes v C); [apply agree_out_refl | lia | cbn; lia] | lia | cbn; lia]).
    assert (Gb : forall x, Ma x <> None -> Mb x <> None) by abstract (intros x Hx; unfold Mb, exl_mb; fold Ma; apply wbytes_grows; apply wbytes_grows; exact Hx).
    pose proof (LMEM_agree_hole v C _ c r Ma Mb HMa Hput AGb Gb) as HMb.
    pose proof (RETC_agree_hole v C (mkW (iset_length s L) c r) Ma Mb HRCa AGb) as HRCb.
    pose proof (lm_rod _ _ _ HMb) as Mrodb. pose proof (lm_map_f _ _ _ HMb) as Mmapb. unfold mapped, INF_FRAME, INF_SCRATCH in Mmapb.
    assert (D0 : cell DPImg.psegs Mb (cv_sp v - 224 + 116) 1 (ir_hold r))
      by abstract (unfold Mb, exl_mb; apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    assert (D1 : cell DPImg.psegs Mb (cv_sp v - 224 + 116 + 1) 1 (ir_hold r / 2 ^ 8))
      by abstract (replace (cv_sp v - 224 + 116 + 1) with (cv_sp v - 224 + 117) by lia; unfold Mb, exl_mb; apply cell_write_same; lia).
    pose proof (rdn2_cells Mb (cv_sp v - 224 + 116) (ir_hold r) (ir_hold r / 2 ^ 8) ltac:(lia) ltac:(lia) D0 D1) as Hrdn.
    remember (Z_to_le_bytes 1 (ir_hold r) ++ Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)) as d eqn:Ed in Hrdn.
    assert (Hlen : length d = 2%nat) by abstract (rewrite Ed; reflexivity).
    rewrite <- Hlen in Hrdn.
    destruct (CRC Mb R1 (is_check s) (cv_sp v - 224 + 116) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0xf40))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - Csp; lia) ltac:(rewrite Hlen; clear - Csp; cbn; lia) ltac:(rewrite Hlen; cbn; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { abstract (intros x Hx; apply Mmapb; unfold CRC_FR6pJ in Hx; clear - Hx; lia). }
    { abstract (intros _; right; lia). }
    { abstract (apply ROMok; exact Mrodb). }
    { abstract (apply ret_ok_lit; [lia | reflexivity]). }
    { abstract (exact A1). }
    { abstract (exact A2). }
    { abstract (exact A10). }
    { abstract (change (reg_get R1 11) with (getr R1 11); rewrite A11; reflexivity). }
    { abstract (change (reg_get R1 12) with (getr R1 12); rewrite A12, Hlen; reflexivity). }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d))
      by abstract (apply Forall_forall; intros b Hb; apply in_map_iff in Hb; destruct Hb as (y & <- & _);
        pose proof (bv_unsigned_in_range _ y) as Ry; unfold bv_modulus in Ry; change (2 ^ Z.of_N 8) with 256 in Ry; exact Ry).
    assert (EC0 : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by abstract (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    assert (EC : CkModel.crc32_z_model (cv_sp v - 224 + 116) (is_check s) (map bv_unsigned d) = exl_crc2 s (ir_hold r))
      by abstract (rewrite EC0; unfold exl_crc2; f_equal; rewrite Ed, bytes2_val, !OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflArmLib6p.wrap8_mod, Z.shiftr_div_pow2 by lia; reflexivity).
    assert (HA32 : 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32) by abstract (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) Mb mem3)
      by abstract (eapply agree_out_weaken; [exact AG|]; intros x Hx; unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *; cbn in Hx |- *; clear - Hx; lia).
    assert (HFa : MFRAME v (ir_put r) (ir_put r) M Ma)
      by abstract (unfold Ma; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    pose proof (MFRAME_of_hole v C (ir_put r) Ma Mb AGb Gb) as HFb.
    assert (HFc : MFRAME v (ir_put r) (ir_put r) Mb mem3)
      by abstract (split; [lia|]; split; [exact Hgrow|];
        intros x N1 N2 N3 N4; rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity).
    exists R2, mem3. split; [exact Hms2|]. split; [exact B10|]. split; [exact B2|].
    split; [rewrite (Hfr2 (8%bv : reg) eq_refl); exact Q25|]. split; [rewrite (Hfr2 (9%bv : reg) eq_refl); exact Q8|].
    split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact Q3|]. split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact Q4|].
    split; [rewrite (Hfr2 (22%bv : reg) eq_refl); exact Q21|]. split; [rewrite (Hfr2 (25%bv : reg) eq_refl); exact Q24|].
    split; [rewrite (Hfr2 (20%bv : reg) eq_refl); exact Q19|]. split; [rewrite (Hfr2 (18%bv : reg) eq_refl); exact Q9|].
    split; [rewrite (Hfr2 (19%bv : reg) eq_refl); exact Q18|]. split; [rewrite (Hfr2 (23%bv : reg) eq_refl); exact Q22|].
    split; [rewrite (Hfr2 (24%bv : reg) eq_refl); exact Q23|]. split; [rewrite (Hfr2 (27%bv : reg) eq_refl); exact Q26|].
    split; [exact (LMEM_agree_scratch v C (iset_length s L) c r Mb mem3 HMb Hput AG' Hgrow)|].
    split; [exact (RETC_agree_scratch v C (mkW (iset_length s L) c r) Mb mem3 HRCb AG')|].
    split; [exact (MFRAME_trans v _ _ _ _ _ _ (MFRAME_trans v _ _ _ _ _ _ HFa HFb) HFc) | exact HA32].
  Qed.
  (** + 0xf48 .. + 0xf74: t4 := 30, t6 := 88(sp), ra := s0, a1 := flush, a0 := ZP, INITBITS, check := the result, mode := EXTRA *)
  Lemma exl_tc_post : forall s c r R2 mem3 A,
    LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 -> RINV (cv_NI v) (cv_NO v) r -> 0 <= A < 2 ^ 32 ->
    getr R2 10 = zw A -> getr R2 2 = zw (cv_sp v - 224) ->
    getr R2 8 = zw (cv_S v) -> getr R2 9 = zw (ir_left r) -> getr R2 3 = getr (cv_R0 v) 3 -> getr R2 4 = getr (cv_R0 v) 4 ->
    getr R2 22 = zw (cv_S v + 168) -> getr R2 25 = zw A6P_JTAB -> getr R2 20 = zw 16209 ->
    getr R2 18 = zw (ir_have r) -> getr R2 19 = zw (cv_P0 v + ir_put r) -> getr R2 27 = zw (cv_I0 v + ir_next r) ->
    exists R3,
      msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3.
  Proof using C.
    intros s c r R2 mem3 A HM3 RI HA B10 B2 P25 P8 P3 P4 P21 P24 P19 P9 P18 P26.
    open_ictx C. pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. open_rinv RI. unfold mapped in *.
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (9, EVar 39%nat); (10, EVar 45%nat); (22, EAdd (EVar 33%nat) (ELit 168));
                (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (27, EAdd (EVar 43%nat) (EVar 44%nat))]
      (ilSx [(addr! (AddrP.f_inflate + 0xf6c))] []) 16%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)]
      (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf40))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "ETP LEFT" G end.
    exists R3. split; [by_run Hms3|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
            | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G;
                first [ reflexivity | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
            | match goal with |- ?GG => idtac "ETP CLOSE LEFT" GG end ].
  Qed.
  (** the two stores after the call (check := A, mode := EXTRA), generic over the stored values *)
  Lemma exl_tail_mem : forall Y A c r M mem3,
    0 <= A < 2 ^ 32 -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW Y c r) mem3 -> RETC v (mkW Y c r) mem3 -> MFRAME v (ir_put r) (ir_put r) M mem3 ->
    LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ RETC v (mkW (iset_mode (iset_check Y A) EXTRA) c (irset_bits (irset_hold r 0) 0))
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))
    /\ MFRAME v (ir_put r) (ir_put r) M
      (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
  Proof using C.
    intros Y A c r M mem3 HA RI HM3 HRC3 HF3.
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HMc : LMEM v (mkW (iset_check Y A) c r) (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A))).
    { apply (LMEM_store_scalar v C Y c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ Y A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMd : LMEM v (mkW (iset_mode (iset_check Y A) EXTRA) c r)
                    (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185))).
    { apply (LMEM_store_scalar v C (iset_check Y A) c r _ _ 8 _ HMc); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_mode_h _ (cv_S v) _ (iset_check Y A) EXTRA (lm_sc _ _ _ HMc)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    split; [apply (LMEM_regs v _ c r c _ _ HMd); reflexivity|].
    split; [apply (RETC_regs v (mkW Y c r)); [retc_tower C HRC3 | reflexivity]|].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.
  Lemma el_s1_on : forall s h, hcrc_on s = true -> el_s1 s h = iset_check (iset_length s (wrap32 h)) (exl_crc2 s h).
  Proof using.
    intros s h Hon. unfold el_s1, exl_crc2. rewrite Hon.
    assert (E : is_check (iset_length s (wrap32 h)) = is_check s) by reflexivity.
    rewrite E. reflexivity.
  Qed.
  (** the three runs, joined *)
  Lemma exl_tail_run : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R3 mem3,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom)
        (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c)))
           (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)) s6p_rom)
      /\ LFIX v R3 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R3
      /\ LMEM v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3 /\ RETC v (mkW (iset_length s (wrap32 (ir_hold r))) c r) mem3
      /\ MFRAME v (ir_put r) (ir_put r) M mem3 /\ 0 <= exl_crc2 s (ir_hold r) < 2 ^ 32.
  Proof using C CRC ROMok.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI HJ.
    destruct (exl_tc_call s c r R M Hon Hhd Hwr Hck HM RI HJ) as (R1 & Hms1 & HC).
    change (wbytes (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 (ir_hold r)))
              (zw (cv_sp v - 224 + 116)) (Z_to_le_bytes 1 (ir_hold r))) (zw (cv_sp v - 224 + 117)) (Z_to_le_bytes 1 (ir_hold r / 2 ^ 8)))
      with (exl_mb M (ir_hold r)) in Hms1.
    destruct (exl_tc_crc s c r R1 M Hck HM HRC RI HC)
      as (R2 & mem3 & Hms2 & B10 & B2 & P25 & P8 & P3 & P4 & P21 & P24 & P19 & P9 & P18 & P22 & P23 & P26 & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tc_post s c r R2 mem3 _ HM3 RI HA B10 B2 P25 P8 P3 P4 P21 P24 P19 P9 P18 P26) as (R3 & Hms3 & HF & HV).
    exists R3, mem3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HF|]. split; [exact HV|]. split; [exact HM3|]. split; [exact HRC3|]. split; [exact HF3|]. exact HA.
  Qed.
  Lemma exl_tail_crc : forall s c r R M,
    hcrc_on s = true -> cv_hd v = 0 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ELJE v (is_flags s mod 2 ^ 32) c r R ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xef0))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M1 s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c (irset_bits (irset_hold r 0) 0)) R1
      /\ LMEM v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ RETC v (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0)) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (el_s1 s (ir_hold r)) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r R M Hon Hhd Hwr Hck HM HRC RI CI HJ.
    destruct (exl_tail_run s c r R M Hon Hhd Hwr Hck HM HRC RI HJ) as (R3 & mem3 & Hms & HF & HV & HM3 & HRC3 & HF3 & HA).
    destruct (exl_tail_mem _ _ c r M mem3 HA RI HM3 HRC3 HF3) as (HMd & HRCd & HFd).
    rewrite (el_s1_on s (ir_hold r) Hon).
    exists R3, (wbytes (wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 (exl_crc2 s (ir_hold r)))) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16185)).
    split; [exact Hms|]. split; [exact HF|]. split; [exact HV|]. split; [exact HMd|]. split; [exact HRCd|]. split; [exact HFd|].
    assert (E : is_check (iset_check (iset_length s (wrap32 (ir_hold r))) (exl_crc2 s (ir_hold r))) = exl_crc2 s (ir_hold r)) by reflexivity.
    rewrite E. clear - HA. lia.
  Qed.
End ExlCrc.
End FXG.
