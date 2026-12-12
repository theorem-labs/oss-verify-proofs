(*         (P2-C,           ): the P twin of                   (      , E12). The NAME arm on the dsl plain image
   (inflate + 0x1184), COMMENT's twin (InflGzCom3p). FNAME clear: head NULL, length := 0, mode := COMMENT and COMMENT's
   code at + 0x126c (nm_skip); FNAME set and no input: leave (nm_dry); else the byte loop (InflGzName1p), the header crc
   over the bytes taken (nmx_crc), then leave or COMMENT (InflGzName2p). COMMENT's code is entered by falling through
   + 0x126c with the whole LFIX (s3 reloaded), so the COMMENT part is InflGzCom3p.arm_COMMENT_core. Made from
   InflGzCom3p by                           *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun InflateInvC ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6P Require Import InflGzChk0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc1p InflGzHcrc2p InflGzHcrc3p InflGzCom1p InflGzCom2p InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom3p InflGzName1p InflGzName2p InflGzNameMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzName3p () := KReplay.lz_vm "#%;JI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C!sH15Logic3notI!s?72eq!s{/!u{4Z00C56Stdlib6ZArith6BinInt1Z4landC!x4s8is_flags!wa>Z!vo?1Z01!tdt7ir_have!zsW4D17b3J6P9InflCtx6p4LMEM00K!tus2iw!usY!tr7RETC!srkLFIX!srj5LVARS!xPg:!vY&Inv4RINV!tokcv_NI!ssoO!ssj6ic_retC8!stU5Hoare6ret_ok!sgW8PropExec4getr!v<nR0K!#66C!#7K,!#5S,4True01C!se@4BvWf!t}kic_sp!#7/73and!#6j=2le!sB<3add!toj9IMG6P_TOP!swlNF_FRAME!swj;INF_SCRATCH!y[nsp!wA>t!wA=pow!sC<6modulo!yRnZP!uin!ssl4ic_S!srkcv!srl5ic_I0!vPn!ssmic_P!thoP!thoWB!thn!ssqN!#FC8or0!uwk8ic_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!sso!#=aj6cv_opq!stj9ic_nofas!#Nd8!#@7$!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZC9!suU2E16SymAux3se!#A><3sub!t|qS!suqI!suqP!suq!xXqZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbelow!swj6lm_ro!#TUeRod6p;rod6p_clea!#Y@klm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#:,U3J6S8ISLayout7is_ptrs!#fQu9iset_hea!#i:t3w_!#G$nh!#Z}j7lm_lens!#>dZMemRel5cell!uV]2DP5DPImg5pse!#lU-!#o813nat!#lV-!sE7!y+h6ZIface7arr_get!x|t7is!w<%!x3mwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#7C9win!#3hv_wind!#9<k5lm_!tvv8ic_input!#5_vc!wkno!tqv6ir_!uqzr!yhvc_outbuf!yhnz!#:Jkizs6p!thnf!#@lj8iframe!tkl7!zK%c!#<7`4cell!{7x!|7Z!#7l9map_f!uaa6mapped!tcrZ!svrS!svrP!svrWC4!#Z;%5Lists4List2In!$24;4prod00K!sFA!$+`j;saved_slots!#|C@;bv_unsigned!sPA7Z_to_bv!$1f?3!$4J9x00I!$$9U6CatSim6msteps00!$$}`mks!}C^D6P6Segs6p7s6p_rom!wsj:pc6p_leave!sxkLREG!sx&!wV76eq_ind!#b?;7add_0_r!#3pY:SymEx2Expr2z!#BPeRod6p8A6P_JTAB!#7Ms7ir_lef!#K5vr_hold!t#xbits!t#xnex!v%u5ir_in!z/<=pow_lt_mono_r!#5{<list01I!#6z&9micromega:ZM!s1';!t&%!u+$!$BE=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$8p72eq01!va=bool!#=4>!sF$1!tZA=!tZ0C!yQ<4find!v^I3!|@<>pow_pos_nonneg!sN<:pow!sJ&!|eB2K!|eM2!u5D5Psatz06!sOK!tLO1!}k@3!sD@2!}kF8!{fE!#^L<!$N}&2!skE7!tZF5!#<,_;InflGzCom2p;cm!$NM$_b!#E=`5IS6hp<is6p!sw&h!#zI<div!#8D<mod!{&$bound!|?69SatDivModCZ_mod!{/&!{Z'!~F75proj1!vSj1p:flagb1_bit!tnCdiv!tn1!y9,!#JB$7ListDef6Forall02I!#~a\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!|#;3app!#?>s6ir_re!u0e6NoVal!#Yu`!tg$ArmLib6p4famA!voeF0'K!y<j5K!#IDc4e!#5R$!t`j1K!$`n?5Instr;branch_!sX$2!u:k6!sok!u:U1!#Z^`<cell_read_at!#5Y78!#OD$_r!#?JH1!#7c<mul!$M&<of_na!$Mg<9mod_small!#675;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#FC;3nat!#Xqa3rdn!#UKeed!#AUC1!$lJ:?!s<26BvBase=bytes_le_to_Z!#<IB1!#;X`9scs!#;Yi=!t`%_o!{F$!#Ka73and01!#4?j3!u%d7pins_okI!t`j0!#G0D3!#G0E3!smE4!#K4J4!sr>3Pol!#e_a!#>H/8mod64_!$\,a!sy7hi!}bfvv!yGd8vb_goals!spef!spk7rg!sp$!#H2`6region00K!smh1!#V_A2!#4e`7flat_ok!#HQ<snd!t1a6sok!t0@fs!#62d8!x&&!xte;symex!#[]$!}5m3ilS!tid4RVal!yma9sym!%'c%1!{Nbsentry00I!t_k!#QJa3run!xle!uK$!t_%!zp<6length!}0bregs_ok!|kc_reg!{\e6reg_i!v^e7changed!soesr_pi!$@<\!so%5sr_i!#4nbinv!wnd4s_pc!sia9mem!#E8_!v2+_log!%1m=N00!#}m@5bv_eq!#jR9x01!#Pq;tra!x@c6s!$C-$!sk]Aux:zw_neg_mod".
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

Section NameArm.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_fixc HF :=
    let X := fresh in pose proof HF as X; unfold LFIXc, INF_FRAME in X;
    destruct X as (G2 & G25 & G10 & G11 & G21 & G31 & G29 & G24 & G3 & G4).

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity
                    | match goal with |- ?GG => idtac "CM REG" GG end ] end
          | match goal with |- ?GG => idtac "CM CLOSE LEFT" GG end ].

  (** FNAME clear: + 0x1184 .. + 0x119c .. `j + 0x125c` .. + 0x126c (length := 0, mode := COMMENT; head is NULL) *)
  Lemma nm_skip : forall s c r R M,
    Z.land (is_flags s) 2048 = 0 -> cv_hd v = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom)
        (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1264))) (wbytes (wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) s6p_rom)
      /\ LFIX v R1 /\ LVARS v (mkW s c r) R1.
  Proof using C.
    intros s c r R M Hf Hhd HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6p_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 8 = 0) by (apply (proj2 (flagb1_bit (is_flags s) 3 ltac:(lia))); exact Hf).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symex_open ilS 12%nat [false; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 256)] v r [fb] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMS LEFT" G end.
    exists R1. split; [by_run Hms|].
    unfold LFIX, LVARS, INF_FRAME; cbn [w_r]. reg_close HR1 Hfr.
  Qed.

  (** FNAME set and no input: + 0x1184 .. + 0x11a4 `beqz s1` .. the leave *)
  Lemma nm_dry : forall s c r R M,
    Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R1 (Z_to_bv 64 pc6p_leave) M s6p_rom)
      /\ LREG_leave v (mkW s c r) R1.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflGzName3p ()) [] "#0edp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&!sX$@O1S1AO1pB1!ty%8AS1Bg008ZS1Cg0094S1Dg009RS1Eg00:0S1Ff4O1g00;JS1G!td4;!td%HO1!s/%IO1O2g00;hS1JO3O1Q1CQ!sz$<FS1Kf!s8$JO3g00=_p,1vg00>mS1Lf6f5f4O3f2!sC$@CS1Mp,1vQ1Lf7f6f5O3f3!sA$AOS1Np,1vf5!t9$B[S1O!sQ'9f8f7O3f6!sQ$ChS1Pg00E<S1Qp,1v!u@$FIS1R!s4%f8!sN$GVp,1vp,1C!sx$Hdg00IeS1Sg00JgS1T!sb+L4S1UQ15Q1G!wY$g00LWS1Vg00M3S1W!sA-O2dO3O2!sJ$M!t/1NcS1Xg00O>S1Yg00OZS1ZQ1Zg00P7g00QHS1[!sP$RYS1\!s0$SlS1]!tV%O2Q!se$U9S1^Q!s<'g00UUS1_Q!wm&!yG&`!s6$1!s%1!sB&aO1S1bO1S1cO1S1dO1S1eO2S1fO2!x#+V2S1g!t4+!st$!z9$hO2S1i!x<$S1jO2S1k!tw$VR!ub,Q1XQ1^Q1Jg00W_S1l!u7'S1m!sB'ZQ!s='Q!yw3!tn$n!tz%oO1S1pO1S1qO2Q!tp,Q1g!sg1!{Q$rO2S1s!tk&tO2S1u!tk$Xl!tk9Z8S!s=$!tk&w!tk-v!tk71!s/'!t`$x!{e%!{k'yO2S1z!tr3!sn+!vW${!tj&|O2S1}!tj$[D!tj9\QS1~!tj+20!tj-!s=&Q!{D'!v8&S21!sK$Y!u'$7O1S22!sJ-S23!sg$!s7&Q1_Q!y=&cO1S24O2S25O2S26O2O2S27!tm$]^!tm9^kS28!t%,9!tm,!s='Q!|}'!tm+:!tm'J!sB-S2;!s_$!s7&Q!tR%<!tR%=!tR$`8!tR2Y!tR%aES2>!t2,!tO+!s:&g00bRS2?!tT0g00c_!sR$!wi$!sD'!w^%2@!s='>!s=-!t&&!ur&Q!sw/Y!sg-!vm+!|{%4O1S2AO1S2BO1S2CO2O2!va-Q!u0/!yD'!tE,hO2!tJ&!s$'g00d9!u~9eIS2D!vn,E!tf$!s7&!{#'!~]+2FO1S2GO2S2H!s|$fY!s|9ghS2I!tr,^Q!s4'!ua-;O1S2JO2S2K!tr&i7!st2!sw,jGS2L!sw0!s4&Q!sd%!sU2kTS2M!sU0M!sU5!sR&laS2N!sR0N!sR0!tk&mop!#77-o@S2Og00o\!s=/10jS2P!#3d,q!s<$2!zC/2P!~8-y!sF$3F!uo/!xQ$!}2/Q!sZ$!}p5!#=+&14T!sf5!|3-RQ2P!|i7!sf+5b!tn1!yb+!zn,g0170!ua08?S2Sg019AS2TQ2T!#8?,[O2S2UQ1\O2S2VQ1ZQ1[!s4&W!v;04g019!#3+-2SQ2VQ2W!vA04g01:m!sL/Q!sO-!v644!uN+<<!s[/R!s[,!v'5!s[,=K!t^7!v154g01>Z!sR1!uR-!u84?i!sR>!u;5g01A8!sX=!u86g01BG!sX>!u88C!#?N,!vv&!u/-!v|@Dep!v|3!sa/!w&?F4!tv2!s^/!tv8GC!sX2!tg3!v0:H!#?B-!uV&!sa5!tA5!ty+Iap!yZ4!t83!sg@K!|E-Q1Y!|5-!#8D,2B!#6_$XO2S2Y!|n$L?!s^2zQ2V!s@$MPp!#F;%\f[fZO3fXfU!ud$N^fXO1g01P1!sI']f\f[O3S2ZfYfV!sL$Q>fY!w9+g01RN!y?,!#9Q+S2[g01SYg01U4S2\Q2Z!sT$VIS2!#E,'!sv$WV!t;'^f]f\O3S2^fZfW!sC$XeS2_g01YiS2`fZ!#AWB4O1S2aO1S2b!#AU'2cO2S2dQ1`g01[1S2eQ2eg01[PS2f!sH%g!#D832Q!sm%hO1S2iO1S2jO1S2kO1!u<$[oS2lQ1Dg01]BQ2\Q2^!t<$2O7g01^[!uH'_f^f]O3S2mf[fXO4Q2_Q2`f[!u>C!s+$!#;v$nO1S2o!#Cw-O2S2pQ1`Q!u-811!#B`%qO1S2rO1S2sO1S2t!ua%uO1Q!u1'_j!u1$m!u1-aC!u1'`f_f^O3S2vf\fY!u1+\!u1E!wB,!t~,wQ22Q!w@$Q2gO1S2xO1S2y!sg-1!s/0!#@N$z!so1!u/+bS!u/$v!u/-cm!u/'af`f_O3f]fZO4Q1BQ2@O1S2{!u7&^!#@z,!#MO$!tc$f!}5-!t6+e;Q2\Q1Lfbfaf`O3S2|!tA'!}W+f!z}%2|f^f[!vE+^!#3-,!t42!#3>+!t4&gcg01i=S2}Q!t-,g01jR!uI'cfbfaO3S2~f_f\!t3+_!#3R,!t31g01k`S30g01m8S31Q2~!v_0nMQ2}!s;&!t<&oh!t<'dfcfbO3S32f`f]O4g0215p,1vf`Q2}Q32O1O3g022B!sX'efdfcO3faf^!sU$3OS33!sX$aO2g024_!sP'ffefdO3S34fbf_!sS$5nS35Q2`fbQ1ZQ2UQ1GQ2jO1O!yG+!s%%yO1S36O1S37O1S38O1S39g0271S3:Q31Q34!uE$5g028I!t?'gfffeO3fcf`!t<$9YS3;fc!#=-$!u=$:^!sR'hfgffO3fdfaO4Q3;fd!#?U/3g02;n!sS'ifhfgO3fefb!sS%e!#=J/3g02=>!sS'jfifhO3fffc!sS%f!#9g53g02>N!sY'kfjfiO3fgfdO4Q2{Q3;fh!#8y53!zH%f6Q!w9&h!#Ew%D!xY$2?^g02@5S3<!s9%!wW$@US3=!s6%f1f0!v8$A5O3S3>Q!wS%l!wS$T!#T60xO1S3?O2S3@f1O2S3AQ!wI$BHS3BQ1<Q1SQ!#Wc+2C2S3CQ15f!#G-%S3DO5!t}%i201opB1120i211r!s1$1Q1X!tM&iQ1ZQ3@!#3g22FO1S3E!#3`,3FQ39!#K:'O5!siA2nO1S3GO1S3HO1S3I!sj%JQ39!xY+!sj@!#4A'2S3K!us%CXS3L!#5Z2!#4}+dO1S3M!#4u-O1O1S3N!t6:2tO1S3OO2S3P!te$G!ss-!t0-!sz7Q!u2;o!u$%R!vJ$T!#41,!w\$S!s]:3H!s]%T!tV$!#8E=!s%13EO1S3U!tm3!sr%V!um;i!sF%W!tq&!#PT/4!sB%X!uU;:!sF%Y!tv62k!sB%Z!uZ;!x{$[O2S3\!tI$p!sO8hO2S3]!sG$w!sG8rO2S3^!vGC8O1S3_!v-/`O5!sq3JO2S3a!sq=1Q!si%S3b!sl'cO5!#T^+!s$/g02D6S3dQ1>!s%$Xg02DPS3eQ2`g02ETS3fp,2fxflQ3C!}y$G!xG4!{>21Q3b!xK6!s$$S3gO2S3hfkg02FVS3iO5Q!t1'0!t1%g02GbO2S3jfkQ3iO5O3g02I4S3k!#5S&ofnfmO3f0O3O2i222R1pB0122O2f0!#4f$Q!#4Y'nQ3AQ39Q!#3d+!#3_$!#3Z2lQ!#33<lQ!~c=lQ!~I$Q!}i1lQ!}V%!}'1lQ!|s%!|b1lQ!|R%!{d1lQ!{T%!{>1lQ!{-%!zp1lQ!z]7lQ!zR7lQ!zG%!yr-lQ!yg%!y?=!se,m!vE>m!vE>m!vE8m!vE8m!vE8m!vE8m!vE8m!vE8m!vE8m!vE8m!vE5m!vEBQ!|W-Q!|R$!{B+pQ3hfoQ!{V3j!s:&O3Q!{D,sfrfq!{D'!{>-!tS%o!wF>p!wF>p!wF8p!wF8p!wF8p!wF8p!wF8p!wF8p!wF8p!wF8p!wF5p!wFC!sc+q!v#>q!v#8q!v#8q!v#8q!v#8q!v#8q!v#8q!v#8q!v#8q!v#5q!v#@!zE>tQ3hfs!zE6s!zE5wfvfu!zE<s!w$>t!w$8t!w$8t!w$8t!w$8t!w$8t!w$8t!w$8t!w$8t!w$5t!w$A!sa+u!ua8u!ua8u!ua8u!ua8u!ua8u!ua8u!ua8u!ua8u!ua5u!ua>!ya>xQ3hfw!ya6w!ya5{fzfy!ya<w!vb8x!vb8x!vb8x!vb8x!vb8x!vb8x!vb8x!vb8x!vb5x!vb?!s_+y!uI8y!uI8y!uI8y!uI8y!uI8y!uI8y!uI8y!uI5y!uI<!y'>|Q3hf{!y'6{!y'4p+01@f~f}!y-<{!vM8|!vM8|!vM8|!vM8|!vM8|!vM8|!vM8|!vM5|!vM=!s]+}!u18}!u18}!u18}!u18}!u18}!u18}!u15}!u1:!xV=p+01AQ3h!x2$!x\5!s=,!x_3Dp+01Cp+01B!xe;!sc&!vG5!tC&!vJ5!s?&!vM5!s?&!vP5!s?&!vS5!s?&!vV5!s?&!vY2!s<&!v\9!sa/B!u-;B!u-;B!u-;B!u-;B!u-;B!u-8B!u-8!xbAE!xb&D!xb9D!xb8Hp+01Gp+01F!xb?D!vA;E!vA;E!vA;E!vA;E!vA;E!vA8E!vA9!s_/F!tk;F!tk;F!tk;F!tk;F!tk8F!tk6!x+AI!x+&H!x+9H!x+8!s'$Kp+01J!x+?H!u~;I!u~;I!u~;I!u~;I!u~8I!u~7!s]/J!tP;J!tP;J!tP;J!tP8J!tP4!wNAM!wN&L!wN9L!wN8Pp+01Op+01N!wN?L!uc;M!uc;M!uc;M!uc8M!uc5!s[/N!t5;N!t5;N!t58N!t52!vpAQ!vp&P!vp9P!vp8Tp+01Sp+01R!vp?P!uH;Q!uH;Q!uH8Q!uH3!sY/R!sr;R!sr8R!sr0!v:AU!v:&T!v:9T!v:8Xp+01Wp+01V!v:?T!u,;U!u,8U!u,1!sW/V!sW8V!sW-!u\AY!u\&X!u\9X!u\8\p+01[p+01Z!u\?X!tj8Y!tj-g02JFS3lQ1DQ3a!s+$!sM'[f0!sL'i231z!t/$3f0Q3@g02JbQ3@O1O6!sW,ZQ3@!sX'p+01WQ!$JX'p+01_p+01^p+01]O3!t/$!s,%WQ!$Jd$!s@%!#rA$CQ1=Q!{I%^Q!$I^%`Q1VO3S3mO2g02KCS3n!tQ$S3oO3!s\<r!s\&pO2Q3n!#hD'O1S3q!s]>G!$%]$3!se's!se&l!se,t!seAAO1S3u!se&v!se%!#^8'1S3w!seAzO1S3x!se&y!se&dO1S3z!s_=24!sW&{!sW%3NO1S3|!t8@11Q!$IP%3}!sd&~!uc&!#jO$b!sC$40O1S41!u'AoO1S42!sl%43!sl$g02LHS44O!saBhO1S45!sa&6!u5&QO1S47!u5D!$A|$48!sd&9O2!#wV-Q49O2S4:O3!vR9!t~';!s]3;O2S4<!$Cw-O!#@<G`!~0&_!~09_!~08cp+01bp+01a!~06!u//`Q3mO2Q!{\7aQ!{N%q!sA8!{&$t!sA8!z^$w!sA8!z:$z!sA8!y|$|!sA8~O2Q!yD7aQ!y-&Q!y%9aQ!xk$!xc7a!x7$Q!x74a!wp$Q!wp:!sk2b!v@=b!v@=b!v@=b!v@=b!v@=b!v@=b!v@Bb!v@=b!v@:b!v@=!{0Ad!{0&c!{09c!{08gp+01fp+01e!{0Bd!wS=e!wS=e!wS=e!wS=e!wS=e!wS=e!wSBe!wS=e!wS:e!wS>!si2f!u{=f!u{=f!u{=f!u{=f!u{=f!u{Bf!u{=f!u{:f!u{;!zNAh!zN&g!zN9g!zN8kp+01!sF$i!zNBh!w6=i!w6=i!w6=i!w6=i!w6=i!w6Bi!w6=i!w6:i!w6<!sg2j!u^=j!u^=j!u^=j!u^=j!u^Bj!u^=j!u^:j!u^9!ylAl!yl&k!yl9k!yl8op+01np+01m!ylBl!vq=m!vq=m!vq=m!vq=m!vqBm!vq=m!vq:m!vq:!se2n!uA=n!uA=n!uA=n!uABn!uA=n!uA:n!uA7!y2@20!y2&o!y29o!y2723p+022p+021!y2A20!vT<21!vT<21!vT<21!vTA21!vT<21!vT921!vT8!sc22!t|=2!t|=2!t|B2!t|=2!t|:2!t|5!xPA4!xP%23!xP8!s=&!xP37p+026p+025!xPB4!v7=5!v7=5!v7B5!v7=5!v7:5!v76!sa26!t_=6!t_B6!t_=6!t_:6!t_3!wnA8!wn&7!wn97!wn8;p+02:p+029!wnB8!ur=9!urB9!ur=9!ur:9!ur4!s_2:!tBB:!tB=:!tB::!tB1!w4A<!w4&;!w49;!w48?p+02>p+02=!w4B<!uUB=!uU==!uU:=!uU2!s]2>!sx=>!sx:>!sx/!vMA@!vM&?!vM9?!vM8Cp+02Bp+02A!vMB@!u3=A!u3:A!u30!s[2B!s[:B!s[,!ufAD!uf&C!uf9C!uf8Gp+02Fp+02E!ufBD!tn:E!tn,p!vu$!%,F'p+02Ip+02H!t8$!sF%F!vM5G!#\a,rO1S4=!#[D%>!zM%1K!sk$O1!zT7G!#\e/2qO1S4?O1S4@!sk&A!sk&!$|`,30!sw'2!syC3O1!sn&B!sn$g02MXS4C!t`F2C!s`&D!s`'O1S4E!s`F3[!s`&F!s`'PJS4G!s`0!t~93UO1S4H!se&I!uq+!$`n&g02QcS4J!uv0!#=&H!#x>%2!#x>82!#x>72!s'$!x,$J!yuBIQ!x]1J!vA9JQ!x?=K!x?;JQ!x+&Q!x#%K!t&<!wq%Q!wl%!sM=!w^%Q!wY%K!wY6JQ!wC6Q!w>%K!w>4!t/2K!uZ>L!uZ;K!uZ2L!u39K!uZ2!sM=!uZ0L!uZ6K!uZ>L!uZ1!ypA!#z`%2!#z`82!#z`72Pp+02Op+02N!ypBM!vm>N!vm;N!vm2O!vF9N!vm2!sM=!vm0O!vm6N!vm>O!vm2!t,2O!t{2P!tT9O!t{2!sM=!t{0P!t{6O!t{>P!t{/!xhA!#|X%2!#|X82!#|X72Tp+02!tT$R!xhBQ!v62R!ug9R!v62S!sM<!v60S!v66R!v6>S!v60!t'2S!tR2T!tR9S!tR2T!tR6S!tR>T!tR,!w`A!#}~%2!#}~82!#}~72Xp+02Wp+02V!w`BU!ue2V!ue9V!ue2W!ue6V!ue>W!ue-!t%2W!t%2X!t%6W!t%>X!#3@'!vf@!$#0%2!$#082!$#072\p+02[p+02Z!vfBY!u<2Z!u<6Z!u<>[!u<'p!yO$1P!%@F,!$rH%!t_$!wa&YQ1J!s`&]O!%>K&!%?O$K!s;1!%<Y$Z!sS,!sH1!%00&!s}-!#77$!s}2!}n%!s}5!sS+!sH1R!s}0!%H1$2S<S4!tJ'!tH3!t6$!si+Q3:!ss-Y!s5,!%8W,!tl+2T!sF-!tT/!u?3!uB+G!s>-^!s5,Q2J!s}-1J!{y&!sO,!s5'!%/l%!sn-!s$9!zPA^!zP&]!zP9]!zP8ap+02`p+02_!zP7!y--_!y-7`!y-:`!y-+`!y-B`!y-7`!y-:`!wX+`!y-;Q4!tE'!y%>`!y%+`!y%1`!y%B!tO3!u:3!y%1`!y%1`!y%<`!y%1`!y%2`!y%>!wW2a!wW:a!wW+a!wWBa!wW7a!wW:a!v-+a!wWBa!wW@a!wW+a!wW1a!wWB!tO3!u:3!wW1a!wW1a!wW<a!wW1a!wW2a!wW;!}XAb!}X&a!}X9a!}X8ep+02dp+02c!}X<!xH%c!xj:d!xj+d!xjBd!xj7d!xj:d!wA+d!xjBd!xj@d!xj+d!xj1d!xjB!tO3!u:3!xj1d!xj1d!xj<d!xj1d!xj2d!xj<!w@5e!w@+e!w@Be!w@7e!w@:e!uo+e!w@Be!w@@e!w@+e!w@1e!w@B!tO3!u:3!w@1e!w@1e!w@<e!w@1e!w@2e!w@9!}&Af!}&&e!}&9e!}&8ip+02!s]$g!#C-9!xS-g!xS+g!xSBh!xS7h!xS:h!w&+h!xSBh!xS@h!xS+h!xS1h!xSB!tO3!u:3!xS1h!xS1h!xS<h!xS1h!xS2h!xS:!vi2i!vi7i!vi:i!u@+i!viBi!vi@i!vi+i!vi1i!viB!tO3!u:3!vi1i!vi1i!vi<i!vi1i!vi2i!vi7!|<Aj!|<&i!|<9i!|<8mp+02lp+02k!#:@;!uh%k!w|7l!w|:l!vS+l!w|Bl!w|@l!w|+l!w|1l!w|B!tO3!te+!w|8l!w|1l!w|<l!w|1l!w|2l!w|8!vR2m!vR:m!u%+m!vRBm!vR@m!vR+m!vR1m!vRB!tO3!te+!vR8m!vR1m!vR<m!vR1m!vR2m!vR5!{NAn!{N&m!{N9m!{N731p+0!uF%o!#MB<!ur$o!we930!v<'30!weA!sP$!we<!sD$!w6$!sn'Y!s5,!we?!tO4!te+!we7!s>'^!s5,!we9!sO-!s5'!we/!sE%O!{75!v;11!tj+1!v;B1!v;@1!v;+1!v;11!v;B!tO3!te+!v;81!v;11!v;<1!v;11!v;21!v;3!zx@32!zx%31!zx8!s=&!zx35p+034p+033!#@^>!ug%3!u}+3!wNB4!wN@4!wN+4!wN14!wNB4!tO+4!wN-4!wN:4!wN14!wN<4!wN14!wN24!wN4!ud25!ud@5!ud+5!ud15!udB5!ud+5!ud-5!ud:5!ud15!ud<5!ud15!ud25!ud1!z2A6!z2&5!z295!z289p+038p+037!z2<!vw%7!vw@8!vw+8!vw18!vwB8!vw+8!vw-8!vw:8!vw18!vw<8!vw18!vw28!vw2!uD29!uD+9!uD19!uDB9!uD+9!uD-9!uD:9!uD19!uD<9!uD19!uD29!uD/!y;A:!y;&9!y;99!y;8=p+03<p+03;!y;7!vW-;!vW+;!vW1;!vWB<!vW+<!vW-<!vW:<!vW1<!vW<<!vW1<!vW2<!vW0!ta2=!ta+=!ta-=!ta:=!ta1=!ta<=!ta1=!ta2=!ta,!x8A>!x8&=!x89=!x88Ap+03@p+03?!#AS8!ut+?!ut+?!ut-?!ut:@!ut1@!ut<@!ut1@!ut2@!ut-!t45A!t41A!t4<A!t41A!t42A!t4'!w$AB!w$&A!w$9A!w$8!t?$Dp+03C!|:<!uG+C!uG1C!uG<D!uG1D!uG2D!uG'g02TS!s>,E!sw$g02U:S4Lg02UZS4MO1g02VFS4NQ!s3'fS4OQ1D!s3$WDS4P!s3+bS4Qg02XFS4R!s;'Y1S4Sg02YPS4TQ4Tg02Z0S4Ug02ZPS4V!#rW$[;S4WQ1D!$7/&!tl$[^S4XQ!s>&`O2S4YO4g02\ES4ZO7g02\eQ!t8&Q4UO2S4[g02]GS4\f0f2g02^9S4]g02^SS4^g02_3S4_O2S4`Q1CQ!s9%Sf0f2O2Q4_O3dg02`?!t?$Jf1O3S4aO4S4bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1^!$9I+`O2f0i277__arith!sI$7Q4L!vp$Q!vx&Q!vs&Q!vn&Q4Q!uR,SQ!vZ$Q4UQ!vP$!v3'JO2S4cg02`^S4d!s<&2!s<$eO4Q4ZO7Q4[Q4b!u-%!tz%!tq'!yI$!sS%ff0!td%O5!yx,!y#%!ya%!yW/F!yv$2KO!&08'2aES4g!sH3!&1$%!x#$h!{10G!sF/!t$-!$:E$2!%^j'00!#j,'!sl$iQ2Og02amS4j!s\,IO1f1O3pB0000i282Ha!|T$8Q!sW$!sh'_!sX0O2S4k!t9-!sU$!u9$!v0%lQ4hQ4f!ts&!uc,!s+%S4m!t'&!tW%2J!tP,!tJ%S4n!tM0!sh0!sF$o!x0$!%os%bQS4pQ4Mg02c1S4qg02c]S4r!sD%dFS4sQ1DQ36O2S4tQ!s?$Q!s:%2xO2!s1'fO2S4uO3O3g02doS4vO2!z#'O3Q!}{,e[S4w!t'%f9S4xQ1Df2O2f1Q!s2%3O2S4yO4Q!~<,fWS4z!zQ9!s=:!{#>g02g;S4{!uw$!&H2%2S4|Q4XQ!zy+S4}g02g^S4~Q4T!{yD!ss%!$z-%2S50Q4Xg02h@S51!sG$YQ1<O3S52!t-&O8Q!t$+!u98g02hcS53!uUTQ4cQ4d!ta'3O2S54!uK'55!saA54Q4XQ50!ts'7!tsBQ!tn^|!#3''}!t6-!sw:!u/J!v|'S56O7O8O8O8!#42:i294__x!%ja$9i2:4__x!#;I$:i2;4__x3!s4$;!|:+Q1^f!#4E$S57Q1^f3!|i$S58!#36&!#;S%f!xr$9!sV$f3!#;n/!{D$5:!sd&!#<2'5:Q58!~F1!}h-9!s+$:!s+$;f0!#3V/K!z/%;!s5,!#<j%KO1f5f6f7O6!#6^$i2<6__sat!#6n$<i2=!s6%1!s6$=i2>!s6%2!s6$>i2?!s6%3!s6$?i2@1H!s1$@!#>52E!#>50EO!&C0&g02i!&;G$+03Hp+03Dg02j\!s0$!%q~+2[!sF$Q!&4t&p+02ZO6O4!%3$'3DQ!%rW-3}O2S5<!&+n+gg02klS5=Q1F!#7u%Q1GQ1HO1S5>O2Q5>O2O5g02lIQ!sL+IO1!s?$S5?Q5>Q!#9>-!#8v$!#931H!#93,!#7i/000!#7;/!sU%J!#8l-!#8fAJ!#9v1128g02m0S5@!&#V,hO2S5A!se'!&VI,!s7%!sE$B!s4'i!#9/15C!uX&1eO2S5D!uT,1e!#;Z+f!s\3E!uP01e!#9e35F!uL1f!#9e15G!#:}&XO2S5H!tF,2X!tF+2Y!tF3I!#;,0X!tF5J!#;,0Y!tF3KQ4lQ4mQ4nQ4o!tR'4O2S5L!tR-4!tR,5!tR3M!tR14!tR5N!tR15!tR3OQ5@!%zO,!wh$P!vH'!%9H&2S5QQ!x#,{!tU3R!sk$!&0E'rO2S5S!sT'l!sk,T!s:'r!y&,s!ss3U!#D,acQ!#G@'!|J%V!#CuC!v|$5>O2!#Cr&i2A7__sat6!sJ%Ai2B!s7&!#4\$Bi2C!s7&7!s7$Ci2D!s7&8!s7$Di2E!s7&9!s7$Ei2F!s7%7!t4%Fi2G!s7&!#59$Gi2H!s7&!#5:$Hi2I!s7&!#5;$Ii2J!s7&!u9%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%M!#\d%!wE%gQ5?!vF&W!z#%5W!#4;$!&V$'E!sL$!#4B&J!#4B%!s'%!x8%JO3S5Xp+03Fg02ma!s`9K!s`/S5Y!#3f&8O2S5Z!sn&!sa-!s[$L!#Na'1ZQ48!t?$O2S5[!sV&!yL%!s\3!t9$[!sy5!t\-L!t\1\Q!tQ+!sy%g02n<!su-48!#6~/I!#6~6J!#6~,5;!#6~CL!#6~ML!#6~4Q5AQ5CQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ!#3b15LQ5MQ5NQ5Og02oPS5]!uQ&V!u}'!tA&!s;'!s8+!v=%^!s4'!v]'X!s^&!u[25PQ5RQ5SQ5UQ5@!sU,Y!#:h'_!t=/5_O2Q!t'+!we/[!sW+`!t67!#3%B!#D#]W!s2$!zS$a!#3@'!#Cc?a!#3x+!z]$!#Et+[Q!#Su$Q4`Q4aO!}j%!#4'1!#@9'8!yR%!{K+!#4;&!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#A:$I!s+$J!s+$K!s+$L!s+$Mi2N!~m&!#4V$Ni2O!s7&!#4V$OO3f0O4O1i2P1E!zU$PQ1BQ5XO1S5beQ5bQ5Y!vC$]Q1Df0!#30&f0Q5\O3g030AS5cg030bS5dg031kS5e!#A_%Ig0332S5f!|?$g0347S5g!su$pQ1DQ3@!s/&!#:3'!s5&l!s50!&8z'!sD&K!}^+!sE%8!sE0!#_\$!sE,!#_x$!s6-E!s62G!s61!#`Z$!s6,!$PN+!sU%J!sE0f!sM+gg034TS5h!sF'!#H_$iQ4L!yd$O3!s$?g035lS5j!s0$74S5k!~h$p+03MO2g038CS5lO4S5mO3S5ng039HS5og03:QS5p!&Gr0!s%a39O1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;Q3}!t\$fO1Q!uTJ!s`%<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO4S6IQ4pQ!{1$;ZS6JQ4_g03<cg03=UQ6Hg03>^S6KQ1rO1O2S6LQ6KQ1JO1O4S6M!sc%Q!s^'?gQ5pQ!tY%N!sO/O!sO&5o!sG$!up$PQ2JQ39!uf&!ta%QO1S6RO4S6SQ4LQ5dO1O3S6TO3S6UO3S6Vg03@YS6W!}&'Q!#KR+f1f1f4g03AdS6X!zl%1D!}x&2f0O!#Pe$3!#;4/!#O+$6Y!#;72LO!#]D8MO!#]D3S6Z!#;I5N!#;I4S6[!#;L;N!#;L4S6\!#;OXQ!#;J'X!#;J6X!uQ$!#;?4Z!#;?H`!#;,/`!#;,:]!#;,&6]!s|71D!#;04x!wz$O2S6^!#G8H54g03BBS6_Q!#Ya'!#G2:!#Vm$!y#,0!y#%1129f0fAO!#F#$!#:1q!s+$N!s+$OQ1gf!#Cx%g03BiS6`Q1rg03CFS6a!{''O1S6bO2S6cO2S6dO2g03Cff1Q6dg03DIQ1XQ!#X/%Q6dO2S6eO2!s;/!yk%!t&$!#jv+S6fO2S6gO2S6h!sz$E4Q59Q6e!s+$hg03E]Q59Q59Q4]p-0Q59O2O3g03F!#E9$D!{r$Df0i2Q1x!vk$Q!s9%Q1Dg03Fh!#Yk$0O2O1i2R1y!sJ$R!sP%f1f1!#<C%1O2Q6dQ6gg03GFS6i!t,'!s%/_!t9$!t4'!s19_!sS&!s}$g03GlS6j!t^+HOS6kQ1_!ta&4O2i2S1m!sc$Si2T1n!s1$TQ1`!};$]!s`$`O2Q6cQ6fQ!tf86`!tfE!sJ$!tf+Q!ta'Q6kQ6`!t\,!tW%!tR'rQ1r!tR'rO2Q6b!x&'g03I3g03IXS6l!tX-aQ6a!tP;l!tJ'af0O1!t:&Q!#9W'!#nb&!t>&!y:'O<OBOBO<O6Q6YQ6ZQ6[Q!#40Dg!z+$f!#JP-!s4$!#68$6g!#JI=6f!#JB?!sb0!sC$!#5DBZ!#5D6Z!#5D9\!#5DG!#4k%!ta']O2S6m!#5G8_!#5G'n!#5GI!#5=-!#fdO!#ekI!#Uu&S6o!#fgk!#js'@O3!#J,'!#fk<!xF$!#6t$!#e^&0O2S6pQ1^f0!vN&q!#4p6!#JH$!xq09f0fCfEO!#VA$!#7Q}i2U!#JW$8!#Ko$Ui2V!s7&!#8u$VO4O3O6O8Q3dQ4NQ1AO1S6rQ6r!u^$CQ1?Q6rO1S6sg03J7S6t!#@?%J!$q^$g03K8S6uQ!#JL$KQ!#JGjLO!#JG?!sE,!#JG$!s6-E!s62G!s61!#JG$!s6,!#JG7!sE+f2!sM'gQ!#JB$L!#JB%!#J?HQ5jO3Q!#J5$Mp+03NO2Q5lO4S6vQ6;O2Q3}O2O!&m9'O4g03L=Q6r!yv%w!#Xk&g03L_S6xf0O1Q6uQ6vQ6HO2O3O2i2W2bs!z`$WO2eQ!#O/+Q5mQ6IO4eQ5cQ5dQ5nQ6MQ6Uf2Q1B!#Yk%6u!sL$LO2!s1'!#Fm%2S6yO3O1!sw4M!sw1OQ6Tp+03G!sw1NO2Q6yO3!se4O!se1!#GG'Q!#G3,!%wu$2JO2S6zQ39Q!#N^+5ip+01^!#8D&g!sA-!#>q-6aQ!$8</!{H$!{@/6sQ!{33!vv'PO2!#ph$1Q39O4Q!wL,Q!wG1R!wG%!wA<SO4eg03M\!uc%O2O6!s$%g03N=S6{!sT/!#KI%IQ6VO3O4S6|eQ6|g03OE!se$!t%'JQ6vO3!sU'S!s/'!#Ka&!#L;+I!#KA+!s$%S6}f0O4Q!tF+J!u<$}O4S6~eQ6~g03PTS7!$}Q/3LQ3mO2S71!%rT63LQ3pO2S7!%jh$S7!sG7sO2S74Q3tO3S75!sG6vO2S76Q3wO3S77!sG6yO2S78Q3zO3S79!sG6{O2S7:Q3|O3S7;!sG6~O2S7<Q41O3S7=!sG543O2S7>!xw$!&}T1!&mN-!s5'2sO1!s$9S7?O!t3$@!t366O2S7AQ47O3S7B!sG6>O2S7CQ!%>\&!&me%3S7D!sS6AO2S7EQ!%8?6!#OF%!sa$F!sa6BO2S7GQ!%38&!t6,H!sS6DO2S7I!%/''!sS,J!sS6FO2S7K!%'p'!sS,L!sS6IO2S7M!%'y7!u8/NQ2OO2S7!s'$PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2p+01\Q70Q73Q7[p+01X!s4$5Q7Zp+01T!s4$7Q7Yp+01P!s4$9Q7Xp+01L!s4$;Q7Wp+01H!s4$=Q7Vp+01D!s4$@Q7Up+01@!s4$BQ7Tf{!s1$DQ7Sfr!s1$FQ7Rfn!s1$HQ7Qfj!s1$JQ7Pff!s1$LQ7Ofb!s1$NQ2OfaQ1VO4!s$?!vt,71Q3nQ!#<z'L!#<zkM!#<z@M!#<z1M!#<z1M!#<z1M!#<z1M!#<z@!sE+f3Q!#<z1M!#<z[Np+03O!#<z&7\Q6P!%AV272!vm&7\Q6;!sD44!sD,5pQ6<O1S7]!sL46!sL1=O1S7^!sL48!sL+g03PoS7_Q6;Q6KQ!${J$S7`!sY4:!tk-K!&0:$7a!sL4<!sL040O1S7b!sL4>!sL07?O1S7c!sL4A!t@1QO1S7d!sL4C!sL-N!sD4E!sD,7_!v0$?!#a`$6@!u_%e!sY4G!v`1AO1S7f!sL4I!sL1BO1S7g!sL4K!sL1CO1S7h!sL4M!ts4E!ts&F!ts%i!sY&2O!#?E'!s$8S7jeQ7jeg03R8Q7\!#5K%pQ3<!#CX$SAS7kO2S7lQ!'+#$7kQ1`Q6PO4Q4pQ!s=0rQ6;!s=53rQ7]!s=6uQ7^!s=6xQ7`!s=524Q7a!sT6}Q7b!s=542Q7c!s=65Q7d!s=6=Q6N!s=6@Q7e!u\6!#U%%7f!tt6CQ7g!tt6[Q7h!t/6HQ7iO4Q4LQ7l!~xCS7mO3S7neQ7nQ7!$KC,3@O2S7oQ1^!'-22!s%~!s%\I!#?z:!s$3S7p!sKE!s$AS7qO1S7rO2S7sO!$Q:&5!#_2$!#9Y&!sE%tO2S7u!sH'T!sH$l!sH0vO2S7!'^l$XQ2EQ1^!',@0aO1S7xO2S7yO2S7z!sP&!#Wb%Kp!#hF&S7{!t+$!s8'Q1GQ7pO1S7|O2S7}O2S7~!sc0!#:o&O2S80!tF$8!th/8!s?$!$Sh0!#;;$!t>%83!y1$!s8'Q!t6$84O2S85!s[0!#;`$!s[&6Q1^!s8,!s[&7O2S88!s[1E!s[-9Q!$:|'!uP&12Q7q!wR$8:O2S8;O2S8<!sh1!#kZ+S8=Q!$LL'N!$LL%S8>O2S8?!uW1:!s[-@!uW$:!tz1AO2S8B!wL1~!vg,C!wK$~!vg0DO2S8E!tk1J!t6-F!tk$J!t61GO2S8H!s[/f!vz$IQ1^f4!#Yl$8!u=$K!t[1!#>_&N!#ww&8LO2S8MQ1^Q8LQ!vN%NO2S8O!#E1$8PO2S8QO2S8RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2Q70Q7oQ7s!#qK/!uR&]!#qK2OO!#qK8!%VP$!#qK08^!#qK5Q!#qK58_!#qK;QO!#qK48`!#qKb!$+/'8a!tB'!s>'!#c0$6m!u@1b!$,S;^!sq+c!s-&d!sy&8c!#qO:`!sZ+e!#c-5S8fp-!#c4p!$O9@3TJS8gQ1DQ!s+%!$Zp+!#7aF1Q12Q!'<L7!#6r-8hO2!t#&3?O2S8iO3!t703I!sN%jO2O3S8kQ4d!#sX+g03TmS8l!u<7f3O6S8mO7S8nQ!$Q$HcQ4dg03UQQ!#e+$8iO3S8oO!$Pm+!#dy>i2X4__p!$Ll$X!wq&!}w&ZQ1ZQ8h!uZ$Q8jO2S8pf0O2f!|\$q!#7a&Tf1!u}&r!#e50!s+$Xf0Q1k!$Ey'p+03SO!$<R$!#us~8]Q8^Q8_Q!|n\8aQ!|828dQ!{4$!{7s8m!$6DW!#j`20Q1!$$n$8s!xk&Q!y{:4O6S8tO7O7S8u!y}I8o!$6y+!#9@$v!yxJ!yp%i2Y4__p!#`2$Y!vc,1Xf!'u4$^f0Q1fO2!'L=$S8wQ1^Q8r!t;$!yk5!s+$Yf0Q1jQ1YQ8p!$Lr,S8x!z,2!td%!z,~O4Q70Q7uQ8\Q70Q5QQ7t!zA~!#6O~!#6O1!$I\%!$%E+!#4K$y!#r]+5!xoIS8z!#3d,^!#qp%!#3Q${Q59!xR5S8|f0Q1}!#FF'!#<1$!#3B~!#3B~!#3B~!#3BS!#;b$54!#:T&yO2O3Q4XQ!#3B,!#3#%}!#3#H!#4<$!~t+S8~!y-I!~o=Q1Zf0!ti$!~w/90!#w|$7rO2S91!~y?|Q1w!yS2!~h~!~h0wQ8[!~h$TQ7v!yg}Q8zQ!|4%u!#O2'p+03R!|4~!|4~!|4~!|4hq!|4;!|1+!{\lq!{\0Q!{OAtQ1m!xn2!{O~!{O0zQ8ZQ70Q2EQ7y!#;9~!#;9p55Q8m!$-C-!#:dJ92!#:d+6pf1O2!#:Z893f0Q2H!#Y6'p+03M!}L~!}L~!}L+!}Is!#9FC!%#3'G!$UB/!#:,L!#F-%xO2!#F'O!}K0Yf0!tO%2!#9o%x!#LT92E!x\~!x\8!}:&~Q8Y!s/${Q7}fZ!#9e}!xoX!wnC6_Q4c!#6N&!xKU|!xK+S94!$8HG!$Y9%!$c8$!xA$|!$7~2!#cB%^!x9%Z!$81~!$81$!x9%82Q8X!s/$0Q81!#>v~!#>v%2=!#e@'p+03O!#>v~!#>v~!#>v+!s%/!x\$!s%:4pQ4MQ4q!%-E/5rO2!s71q!s7238!s7,tQ!%-e$O3O3Q!%-d8Q4w!sQ$!s+%!$di$f9!s<1xQ1Df6O2S95f9!sK'O4!sM,!sG$9O2!sD/O4O4f!t,93!s^08O2S96!sa1f2!tP67O2S97f5!tP-4!t>1!#Pmz!%,z&2z!~%-8!#Wc:;O6S99!%,hy!tV$4?O2S9:!tg-bO2S9;!#4R'!si?9;!s^-AO2S9<!#:Y5!#6$U!#cU%!t#%rO2S9=Q9:O3Q6_Q!t2+!t0`!wR%9:!wJ+>!sug=!tiJ!#>f:!xt9<O6S9?!#IL`9<!#ID2!{$]!wH,!u#:=O6S9@O7!%5c~X!%7S&a!|W-A!t`;>O6S9BO7S9C!t_~!t_%4!t_-D!t_;?O6S9EO7S9F!t_w!#kM%!%:2&S9G!tW;@O6O7S9H!#O=/!s$3!#DwE:!s+$;i2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x!s\%\i2]4__x7!s4$]i2^4__x8!s4$^i2_4__x!t$%_!#PU-i2`4__p!$gu$`i2a4__p!t<%ai2b4__p!t<%bi2c4__p!t<%c!#;wP!#xI'8O2S9If9!$#T%Yf7f8O2Q1Yf8f!'Hj%!$`2$Z!s@%f6O3!sa&9O2S9JQ9JQ1Xf?!#RO+5!st%f!sy%9Jf@!$10$!#ab+!s`$KfB!sH&KfD!tM'Q8pf9O2fF!#Ho$9!#gX0!s+S!%;j1!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!#T<-!s+$`!s+$a!s+$b!s+$c!#ok%uQ1}Q2<Q29!#~B+^!#~B&9L!s8-!#~%$^O!%W:&^!$D@'^O!%\G+!%2n,!%22'!%81&!#C^&fJfRfZf^fbp+03Op+03Qp+03Rp+03SO!#CA$!#FX~!#FX$5Q8W!s/$3Q84fR!#D5~!#D52!{?<!#D2737O2S9M!#Ck,!%Kn-yO2!#C|%S9N!#C}3S9O!#D$8!#C#/7!#BP%5O2S9PO4f7!sG5!s6$97f7!#Ba+S9Q!#C|0y!#CN195!sU/!#CDi!#Bg<9O6S9RO7S9S!#@ge54!#@\'!#@r%nO2S9T!#>|I!#@:D!#?FP:O6S9!v3=9!s@<?!#DMAT!#w[3c!yP%!$dL'9W!#>d_9AQ9@O7S9X!sg[DQ!#>U$Y!sg[GQ!#=]$Z!sg+94!#;}&S9[!#<-R!#;~$!#;v$!#;n$!#;f$!#;J-!#;B$!#;:$!#;2$!#;&$i2d4__p!#<@$d!~zN!#;5'6O2S9\!#M5$]!#:y+1f6O2f5!#:y'!sF$^Q1Xf;Q1Xf<Q1Xf=Q1^f7!+ny$9_!#:q2!sX$`f?!#:q%`fA!#:q-!sD$afC!#:t$7!$6H$9b!#:k{!#:_A!s+$d!#:e/;Q2:Q29Q!#:V/!#:L+!#:BF!#:p'fJfZf^!#:?7!#9s$!#:?~!#:?$8Q8V!s/$6Q87fN!#:?~!#:?K1DQ!#9HG8Q9PO4f8!s=4!#8g%6f8!#V9O97!sW1!#9_48!#9_v9U!#M2x!#gr$!#ToO!#9o'!#Tdg9:Q54!#TY%!#:p~!s_%!#:;>!s@;@Q!#9mJ!#P<D!#N}D!#Mq,!#8h+!#MoT!#8g?^!#8mF!#8eTDQ1XQ9^!#La$XQ1Yf1f7!#Lm$7!#Lm42!#Lm%9I!#8^%Xf>!#Lj%^f8Q2!'vr/!#8e$8O2S9c!#8[&9c!#8Q$!#8e&8O2fE!#8b$8!#i-0!#LR~!#8ki!#LC+!#L9P!#9K'!#L:%!#L88!#8G$!#8w~!#8w$<Q8U!s/$9Q8;!#kj}92Q93f0!$P>+^O!%{K0^!$J,$!sD,fI!#yX~!#yX~!#yXy56!#sYV8:!#x~^^f0!,,`'^f1!st$!}14Xf!&H$'!x''!x70H!#y3~!#y3-8?Q8T!s/$=Q8>!{4~!{4'!~o/fJ!$%H~!$%H~!$%H~!$%H>!%yO-9d!{C-9d!zi[!%sA$57!zb?!#3u+!x'~!x'6!zb&BQ8S!s/$@Q8A!#Hg~!#Hg/!#>95!#[w'9N!#[@3e!#HvE6!#Gg&Pf6!#H-/6!sO;5!sO1S9f!#[H3xQ1Df4O2S9gO4S9h!#[1u8!#j/$i!#Hkv!#[4%hO2S9j!$X7/Q9R!#u$hjO!#t1_9A!#K`^9DQ!#zM]9GQ9?!sd-55!#GQo!#GE<!#G3D!#Xo&5O2!#Xs$k!#G7%5f1O2f8O2Q9\!#FV+!sI$lf;!#FV%lf=!#FV-!sD$mf?!s[$!#FFo!#F:;!#F--!&HE'!#Ei-O2!#X&;!#Wy=:!#F&-^!#E{2!#5}$!$0-~!$0-~!$0-1!y2<!#5cI9PO4f6Q!#5&%!#4hF!#41[9R!#UyG!#UL5!#c6$!|x~B!#Q?+i2e4__p!#x@$e!w7OkQ1Xf8!#QE$!+@o&f:!#bm-^f6!#P~19lf>!s0+@!s0&m!#vb$^f6!#PmN!}Ab!s+$!#PU%!s+$e!#P[7!&S<'!#P[/!}]3!#bWG!}\/p!#P\6!}A%!#@j~!#@j$EQ8R!s/$CQ8D!$=H~!$=H&7!$wy'p+03P!$=H~!$=H~!$=HK!#4::!#44+f!#d>39Pf3!#cg,2Q9g!#c`F!#4L^!#AqV!$V^+!#Az$qO2S9n!$4Cg!$MN$2O2Q4dQ9n!#Bp'U!#tJc9!#B$_?!#B$_@!sd-!$1J-!#8+~!$08K!#7j'!$/<&1f5O!$/<+1YQ22f5O2f9!#ai25O2S9o!#B9'o!#B905O2!#sk$^f5!$/CH!#7tg!#7h/6Q2!#UQ0!&j8'!#7L>!#4W&fJp+03P!#B&~!#B&7!#7I%HQ8Q!s/$FQ8Gf^!$-9~!$-9Z!$--3g03V4!s-&]Q1DQ3L!%j6%!$-H&!%\W%2O3!$KM'!$KKN2!#QX+7Q!$,p19gf3Q9P!#61G!$+ji4|!$+j/aO2S9p!#O]a!#ppX!#sc@pQ4XQ!$'r'!#q$I!$'PC!$'1D!$&j,!w-W4|!$Y]8!#qt2!$'[~!$'[+!s+$!#qlN!$'?0!#qK&!#GH1!$'$-9`!#GA'`!#GA'a!#GA$CQ1Df7!$[E$!$&o~!$&oS3Q21!#6fX!$]C&!%<h%!#G>$f!#6s6p+03Z!$&r~!$&r/KQ8P!s/$IQ8J!#py~!#py'f!&Jj$fDfF!#hj~!#hj~!#hjy!%vs/6o!#h=T!%un$^f!%=E$!{z4!#h='fD!wF~!wF0!y|&OQ2O!s/$MQ8Ng03W>!%De+O1g03XQ!s7/O4!%_sH!#^^%g03YdS9q!%_u%M!%_ukNO!%_u?!sE,!%K%+!%_u-!s6-G!s61!%I]+!%_u=!sE+f4!s>&8LQ!%_fSOp+03P!%_f&9rQ69O2S9s!y@$Q9sQ7r!#Fi'!%IL&9qQ9rQ6:O2S9t!sO&t!sO><O2S9u!sO&u!sO>=O2S9v!sO&v!$rU$!sO8>O2S9w!sO&w!$mY$!sO8?O2S9x!sO&x!tI>@O2S9y!sO&y!sx>AO2S9z!sO&z!sO>BO2S9{!sO&{!#zr$!sO8CO2S9|!sO&|!&|=-!sO2DO2S9}!sO&}!tI>EO2S9~!sO&~!ul>FO2S:0!sO%:0!sx>GO2S:!%MB%:!&-f&!sO7QO2S:2!sO&2!ul'!%`/C:3eQ:3eg03ZiQ9rQ!%`&$6lQ1DO2S:4Q3=!s4%Q69Q7rO4S:5Q4pQ!s@0:!s@&6!s@4<!s@&7!s@4=Q7xO4S:8!s@4>Q7|O4S:9!s@4?!st&:!s@4@!sZ&;!s@4A!s@&<!s@4BQ8:O4S:=!s@4CQ2JO4S:>!s@4D!st&?!s@4E!tj&@!s@4F!sZ&A!s@4GQ5>O4S:B!s@4Q!tj&CQ4LQ:4O1S:D!#3b@S:EO2S:FeQ:FQ1VQ2OeQ2Oeg03\3!#7#%N!#7#kO!#7#@O!#7#1O!#7#1O!#7#1O!#7#1O!#7#@!sE+f5!sM'!%X=&O!%ov[!#Cu$!#76%Q:!{d$GeQ:GQ70g03]=S:H!%~s%N!vn&O!vnlP!vnAP!vn2P!vn2P!vn2P!vn2P!vnA!sE+f6!vn3P!vn\!#G`$!#:~&:IQ3=g03^FS:JQ4^g03_MS:KQ!&RP$40O3S:Lg03`TS:MO4S:NO4S:OQ1XQ!w>-!sm$Q!sh$Q:KQ!&PH%OO3S:PQ!s^%QO4S:RQ2O!%]%$!#5z$5<O!&=P$!&tn,40!'-E%!%]G/PO1O2S:S!%]G2Q!%]G9R!%]G5:T!%]G5S!%]G5:U!%]G;S!%]G5:V!#GQY!%]G'!&NI':W!tB'!s>'!%\S-6n!uH3X!#H7/5@Q!%\a%S:Y!sZ&8e!%]=:b!&Bk&!%]:5:Z!#H~[!%Lx,!$%@E!%?713}O2!&@E+!#IGN8{!uY'Zf!&{K$!#IH:!%MU0!%Yq~!%Yq&:SQ:TQ:UQ!y@\:WQ!xZ2:YQ!wk$!wn]!%L5I!wh240!#`/$dQ5!$?9QB!%Cg09!~c%Zf!~Q-!ww5!#Vq$f!%L&6!%Wl~!%Wl+!#CV'!&<4$:IQ6;O2S:[!yz&!#4m%:[!u<,O2eg03a4S:\Q:IQ:LO2eQ4^p-0g03b:S:]!#6%&NO3g03bWS:^!#6J,g03c\S:_!sL-S:`O4Q!sv&`O2n010!s#$20101eQ:OeQ70Q:R!#PG%!#36%z!tn%3P!#6O$!zF~!zC[n!#33T8oQ4e!#3'Yq!x;,8r!#Jx%!#3+8!%ew0U!#3+~!#3+~!#3+cu!#3+N8o!#7n&O!#3+i8w!|o&8r!s{$!#3,CjQ!%cs1U!#3,~!#3,>PO2S:a!#Qu'!#3,$a!u<,O2e!~0'P!#3$'Q!~{,QO3Q!~v0Q!~q,QO3S:b!~q,b!~q6Re!#[\%g03d9!sn/!#P[$!sq$O2S:cQ:NQ4pQ:cQ:QQ4LQ:c!#E$$S:dO4S:eeQ:eg03eCp,2fxQ2`g03fPS:fQ5tQ4pQ4^Q4_!s/-LQ4^!sh'gQ4pQ1?Q7kO1g03g^S:hQ6HO1!s>-Q:hQ6RO1Q4L!s9'!se'iQ7mQ:EQ:dp+03P!#Ge&!#IJ]QO!#IJ?!sE,!#IJ$!s6-E!s62G!s61!#IJ$!s6,!#IJ7!sE+f7!sM'!#IJ&Q!#IJOS:jQ5j!#IK%!#yu%2Q5lQ3g!'WZ%OQ3ig03hdQ6K!&Iq6!s+-2u!%w|7:kO1S:lQ4pQ7kQ5p!&b|$!s4%7f!s/&6P!sF-x!sF+5pQ2y!s4/36!s407!s408!s4+6;!s/'R!t8']!s/'^!sA'L!sa,5u!so/5v!s40w!s40!tk05!tk,6N!t/'e!s/'d!sO-}!uj,`!s/'g!s/'h!s/'c!sX,63!sX,i!s=-5!s=,b!s=-!v$,7aQ4L!{e%3!s$aS:mQ4Lg03inS:n!&Y|$6!z:&:4Q!#[r'!#[a'!#[P'!#[?'!#[-'!#Zu'!#Zd'!#ZS'!#ZB'!#Z1'!#Yx'!#Yg'!#YV'!#YE':C!s/&!#YN'2fQ8:O4!s=4!&j-%!sB8g!s=9x!s=9y!s=836!s=97!s=98!s=99!s=85q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9!vI95!vI95z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!y#962!s=93!s=94!s=95!s=9!y>96!y>96!y>&!#aQB!s$c!tF$JQ:L!s/'PQ4LQ:J!#3E$Q4L!#=|%:!&a$$!sB&Q!#><$!s%%7k!#gw%oQ6lO2S:pQ7kO2S:qQ3=Q!s4$!s/$oQ6lQ3=!sV%!#Z~$O4!&az%R!ux&!sYA;Q3}O4!&g4+Q6HO4!tb$q!#5E%9S:rQ6}Q4]Q3<g03k5S:sQ4N!&`x$2S:t!s~$!s9+Q!sU$O4S:uO2Q1CQ:tg03l?Q2`Q!#@%%_Q:gQ:ig03mAQ3g!#?2$g03nNQ1DQ:jO2Q:dO5Q!&b,&8Q:uO3dQ4!&yf$=Q3nQ3gO1S:vO2f4f3f2f1f0OL!'mL-g03nnS:w!#b\%Q!#b\kR!sE,!#@86!sE,!#@8$!s6-E!s62G!s61!#@8$!s6,!#@87!sE+f8Q!#@81R!#b\[Sp+03T!#b\'xg0404Q:rO1S:yf0!&Qd%6Q15O1S:zQ!'l<%419S:{f0g042Ag043JQ7mg044SO2Q:yO2O2Q:MO3S:|!&RJ%1Sf!&&%$:}!&_{%Sf1O2O3!#JZ,1!x'$45WS:~!#GE%PQ:xQ:rO4!'ri4!+oP%3!+oP4nQ6uQ!uB$6\!uB%;0O2O1g047_S;1Q:!sg$Pg048g!sG&2O!,:a&!#rO$i2f1!'&i$f!'tB1!yo+R!yolS!yoAS!yo2S!yo2S!yo2S!yo2S!yoA!sE+f9!yo3S!yo\Tp+03U!yo';3Q!ye,:zQ!y,+!x|+T!x|8Q!xw+QQ;3!xw:R!xw&Q!xw9;3Q!xm%Q;1Q;3!ss&!x^3!xY%!'ys@S!t7&R!'ys8R!'ys7V!v#$!uY$!'ys6!yi1T!yilU!yiAU!yi2U!yi2U!yi2U!yi2U!yiA!sE+f;!yi3U!yi\!vh$W!yi+4!yiCV!yiBSQ;4!yi:T!xX&S!yi:4!yi/4!ss&!yi3!xH0U!xHlV!xHAV!xH2V!xH2V!xH2V!xH2V!xHA!sE+f<!xH3V!xH\Wp+03X!xH+5Q:yf1!xH51Sf3f1O2!xN&W!xNBTQ;5!xN:!+|z%3!+|z1!&o=&;5!xN/5!ss&!xN1!#31@W!t/&V!#318V!#317Zp+03Y!v&%!#314!ya+W!yalX!yaAX!ya2X!ya2X!ya2X!ya2X!yaA!sE+f>!ya3X!ya\!v]$Z!$$,'yf3!y^86!y^-Z!y^BW!w>&X!w>lY!w>AY!w>2Y!w>2Y!w>2Y!w>2Y!w>A!sE+f?!w>3Y!w>\!zz$[!}y+6!}/:X!{~&W!{~1!&u9&;6!}//6!sP%!}/3!x<57!x<-[!x<BX!x<&Y!x<lZ!x<AZ!x<2Z!x<2Z!x<2Z!x<2Z!x<A!sE+f@!x<3Z!x<\[p+03\!x<+7!x<:!,0Y%3!,0Y15!x<'7!x</7!sP%!x<0!#6C@[!t,&Z!#6C8Z!#6C7^p+03]!u6%!#6C5!yO19!yO-]!yOB[!yO&\!yOl]!yOA]!yO2]!yO2]!yO2]!yO2]!yOA!sE+fC!yO3]!yO\!wD$_!yO+8!yO:\!xH&[!xH1!'$+&;8!yO/8!sP%!yO1!w`/\!w`&]!w`l^!w`A^!w`2^!w`2^!w`2^!w`2^!w`A!sE+fD!w`3^!w`\_p+03`!w`+9!w`:]!w`&\!w`19!w`'9!w`/9!sP%!w`-!~/A_!t'&^!~/9^!~/8bp+03a!u4%!~/6!xs'^!xs&_!xsl`!xsA`!xs2`!xs2`!xs2`!xs2`!xsA!sE+fF!xs3`!xs\!ve$b!#AT'!xp8!-6V%3!-6V1!'1W&!w+%`!w+la!w+Aa!w+2a!w+2a!w+2a!w+2a!w+A!sE+fG!w+3a!w+\!zp$c!|y+:!|A/!tc$_!|A1!wH3a!wH&`!sH$S;;!wK+=Q3nQ:kO1S;<!sH,O3S;=!'\{'!su%!s[3!x$+a!x$lb!x$Ab!x$2b!x$2b!x$2b!x$2b!x$A!sE+fH!x$3b!x$\cp+03d!x$+>Q:l!x$+>!w7%4LQ:nO1!x,>!,8{%3!,8{1>Q!wz%!,8{&!#?O$ef0O1Q;=g049kS;?Q16!s8$16f1O!&Y#$CQ16f2O1f1!#X=$C!vB$Bf3f2O2!s/%1O2O3S;@!sz%!sI,2f1!sI%2f!$=}$!ss%3O1!sA$!tR&S;AQ;!/a7$6f4O1!t$$!+-9'4:I!#k+%3f0n20!$-U&12!s-%0i2g2b!#7:$gi2h2b!&vi$h!s+$TS;BQ!uM4;ApB112g!s+$h!s+$TS;Cf0Q1<Q1UQ1<Q:k!,da$;DQ;<!'SJ%:kO!%cB&!/>-$;D!uU$!s1$<O2O3d!$2{%@S;E!#Cm&!su,Q1W!s2%O2dO3Q;<O3S;FQ6XQ1=Q;<Q1=!x<5!-=3%3!-<t$S;G!x?+@f0!s?,O3i2i1!$sD$if1Q;Df0O6!su5c!su&b!y31?Q;D!s=,O3g04:m!#<8=e!sm&d!#<88d!#<87!sX$gp+03f!#<80f@Q70!#3?&!uW-!st&!-?g7!so&!t[$O3S;Hf@O3S;IQ;BQ!x813g!x8&JQ:v!x8&3g!x83J!x8+:v!x82K!x80!su$!x8&3g!x8%:vO3S;LQ3l!x8$J!x88f!wv%!,9F1B!}M&!,9F&!x0%Q;EQ;F!sv'D!sv8gQ;J!s~$!y0&M!sz+C!t8%f!sy2KQ;L!z'&:v!sy8h!s_%!-<g1D!y3&g!sv0f3Q;J!y{-!tN/!sW&!tO'f0i2j3Hms!vp$j!vv%Q;<f0!+L_%@Q:v!s3-!'YN,f@!'YK$;NQ3oO3S;O!#4B&!sD'pO2S;P!'YK$;Q!sD3sO2S;R!'YH$;S!sD3vO2S;T!'YE$;U!sD249O2S;VQ4:O3S;W!sD3;O2S;XQ4!}{$YQ!$f%%!sG->O2S;ZQ!'WH'e!$9|$S;[!sP3AO2S;\Q!'WE7!,@J$!s^$]!s^3BO2S;^Q!'WB'!t0+_!sP3DO2S;`Q!'W?'!sP+a!sP3FO2S;bQ!'W<'!sP+c!sM0IO2S;dQ!'W67!u%-eO2S;fO2S;gO2S;hO2S;iO2S;j!st/!,x;+qO!,v[%;kO2S;lQ3n!#<C%!tV+!x|$nO2S;oO2S;!xm$qO2S;rO2!{D&!#SW$d!-SH$1=!t9%f0!yX$!z{%p+024Q;Nf8Q3mQ4]Q4^Q:{!s2$pQ:zQ;k!s/&!ti,n!ti&Q4LQ:z!#=l$S;s!#k2$O6Q70Q;QQ;r!tR3p!tR2q!tR/0Q;Pf8Q3p!tR-pQ!s|2SQ;q!s|3s!s|2t!s|-1lQ;Rf8Q3s!s|-s!s|3UQ;p!s|3v!s|2w!s|/hQ;Tf8Q3v!s|-v!s|3WQ;o!s|249!s|14:!s|/PQ;Vf8Q49!s|,49!s|3YQ;n!s|3;!s|2<!s|/OQ;Xf8Q4;!s|-;!s|3jQ;m!s/$[Q;i!t,3>!v%2!}|'f!zF%!t9,KQ;Zf8Q4>!t9->!t93]Q;h!t03A!t05!~\4f!|Y'!t>,GQ;\f8Q4A!t>-A!t>3_Q;g!t>3B!t>4!#3<$!uH4CQ;^f8Q4B!t0-B!t03aQ;f!t03D!t05E!t04f~Q;`f8Q4D!t,-D!t,3cQ;e!t,3F!t,5G!t,5zQ;bf8Q4F!t,-F!t,/!s|2I!wM7!#5$1!wM2fyQ;df8Q4I!t2-I!t2-!%%^+g04;GQ1=Q!#4z$!#Lu'd!#Luke!#Lu@e!#Lu1e!#Lu1e!#Lu1e!#Lu1e!#Lu@!sE+fKQ!#Lu1e!#Lu%S;t!#LxT!vC$g!#Lx%g04;eQ:mQ;k!v~$1Q3nQ;tO1S;uf<Q;kO!+-Z$=Q;u!xQ$!#9R$;lQ;uO3!x_&3n!ti,f!ti&O1!xi2!sE%g!yg/g04<j!s^,O1Q1SfA!tY$f0O6i2k1!$U7$k!%/H4!#@<$!#?|$!#?d$!#?L$!#?4$!#>t1!#>j&Q31Q;HO1S;v!tV%!sI-!#>c5Q!sM$!'`%1!#>T&Q!sj6!#>E%!sA7!#>6%!sA-!s>%!#>#5!tE-!{\&2!#Gy%!{R'5h!sn+!sH,O2O2eQ;IeO4!#H/%!#D=%i2l4__rc!s4$l!wA$ji2m4Hinv!s4$m!+5a$n211100001012!#Oq%!sF$@i2n3Hfr!s3$n!sSEo3H!/YL%o!sSC!s+$2!sL'0!sL-12Q000i2p1e!u/$pi2q4Hsok!s4$qi2r4Hfb!+,&$ri2s3Hv!$]G$si2t5Hpin!#G:$ti2u4Hsc!sP%ui2v3Hs!v&%vi2w3Ef!s]%wi2x2!s2&xi2y3H!s3&yi2z4Hfbr!s4$zi2{3C!$^N%{!#dC@F!#O1%E!#O18E!#N;7Ip!+m;&G!#dC2ei2|7Rhold6!xO%|i2}5!s7$!sI$}i2~5Rbit!+&g$~!vu+0!wp:305RoutppB0130!sUE14!sU$B0131!wz7!sT123Rin!sS$2!sSE33Rp!zZ$33!sSE44Rl!#^T$34!sTE54Rpt!sT%5!sTE63Rnh!sS$6!sSE74Rhv!t%%7!sTE84Rnx!sT%8!sT?!}k$393G!$eG$39i3:3G23!s3$:!wmE;3G2!yK$3;!tcE<2G!}b$3<!sRE=3G18!sS$=!sSE>2G9!sR$>!ubE?2G4!sR$?i3@2G!u`%@!u`EA3G1!t3%A!sS'!#4E;3B3G2!t4%B!u4EC3G!$i_$3C!sSED3G3!vc%D!tUEE3G2!sS%E!sSEF3G1!sS%F!tUEG3G1!yu%G!sSEH3G25!sS$H!sSEI2G!yg%I!x:EJ4MretpB213Ji3K3Fd!sA$3K!sg$Ki3L2F!y[%L!uvEM3F1!{k%M!sSEN3F!xO&N!sSEO3F3!uJ%O!sSEP3F4!vx%P!sSEQ3F4!uW%Q!sSER3F5!uW%R!sSES3F7!u&%S!sSET3F8!tU%T!sSEU3F9!tU%U!x|EV4F10!w/%V!sTEW3Fsv!sS$W!tV?!yS%X6Mmap_W!yH$Xi3Y!s6%P!s6$Yi3Z!s6%S!s6$Zi3[!s6%Z!s6$[i3\!s6%f!s6$\i3]5Moutc!s5$]i3^3Mfr!s3$^i3_3Mzs!s3$_i3`4Mou!zt%`i3a4Minp!s4$ai3b4Mwin!s4$bi3c6Mcode!s`%ci3d5Mwork!s5$di3e5Mle!#?b$3ei3f3M!#?T$3fi3g4Mrod!s4$gi3h3CSb!s3$hi3i5Csp47!s5$ii3j3CP!u{%ji3k3CI!s3%ki3l3CI!v,%li3m3CS!s@%mi3n3CS!s@%ni3o3CSI!s3$oi3p3CZ!sM%pi3q3CZO!s3$qi3r3CZ!sM%ri3s3CZ!vx%si3t3Cf!sZ%ti3u3Cf!t%%ui3v3Cf!sZ%vi3w3Cf!sZ%wi3x3Cf!wQ%xi3y3Co!sg%yi3z3Co!sg%zi3{3Co!sg%{i3|3Co!sg%|i3}3Co!sg%}i3~7Cnofas!w\%~i406Chook!vz$40i415CTOT!yR$41i426Cflush!s6$2i433CWB!s3$3i443CP!sP%4i453CI!s3%5i462C!tN$46i473CZ!tu$47i483Cs!xr$48i494C!#5+%49i4:2RIpB014:i4;2HV!s2$;i4<2HF!s2$<i4=3HRC!s3$=i4>2HM!s2$>i4?2Hh!s2$?i4@2Hf!s2$@i4A1!sI%A!|H$!s=$21i4B1c!s=$Bi4C1s!s1$Co").
Qed.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  (** the header crc over the name bytes taken: + 0x1208 .. crc32(check, next, copy) (s10 := ra across it) .. + 0x1234
      (t4 / t6 / ra / a1 / a0 reloaded, check := the result) .. + 0x1250 *)
  Lemma nmx_crc : forall s c r copy len R M,
    hcrc_on s = true -> 0 < copy <= ir_have r -> 0 <= len < 256 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    CMLx v r copy R -> getr R 20 = zw len ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M1 s6p_rom)
      /\ CMX v r copy len R1 /\ LMEM v (mkW (cm_s1 s c r copy) c r) M1 /\ RETC v (mkW (cm_s1 s c r copy) c r) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (cm_s1 s c r copy) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r copy len R M Hon Hc Hl Hwr Hck HM HRC RI CI HL H19. pose proof Hon as Hon0.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G12 & G8 & G27). open_fixc HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (cm_flags_b1 v s M (is6p_flags_h _ _ _ _ Msc)) as C25.
    assert (Hfbr : 0 <= (is_flags s / 256) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (Hfb : Z.land ((is_flags s / 256) mod 256) 2 <> 0) by (intros E; apply F1; apply (proj1 (flagb1_bit (is_flags s) 1 ltac:(lia))); exact E).
    remember ((is_flags s / 256) mod 256) as fb eqn:Efb.
    arm_symexP_open (cmx_pins ++ [(27, EAdd (EVar 43%nat) (EVar 44%nat))]) (ilSx [AddrP.f_crc32] []) 16%nat [false; false]
      [RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 256); (49%nat, 8); (50%nat, 2 ^ 64)] v r
      [ir_next r + copy; copy; len; fb; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC1 LEFT" G end.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (27%bv : reg) as A26.
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat copy).
    assert (Hn : Z.of_nat n = copy) by (subst n; apply Z2Nat.id; lia).
    set (d := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof (cells_rdn_bytes DPImg.psegs M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp
                  ltac:(clear - Rnx0; lia) ltac:(rewrite Hn; clear - Hc Rnx0 Rhv0 Rnh; lia) ltac:(clear - CI0; lia) ltac:(clear - CI0; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M R1 (is_check s) (cv_I0 v + ir_next r) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x122c))) Hrdn
                ltac:(clear - Hck; lia) ltac:(clear - CI0 Rnx0; lia)
                ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rnx0 Rhv0 Rnh; lia) ltac:(rewrite Hlen, Hn; clear - CI0 Hc Rhv0 Rnh Rnx0; lia)
                ltac:(unfold CRC_FR6pJ; clear - Csp; lia) ltac:(clear - Csp; lia))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { intros x Hx. apply Mmap_f. unfold CRC_FR6pJ in Hx. clear - Hx. lia. }
    { rewrite Hlen, Hn. intros _. specialize (CfI ltac:(clear - CI0; lia)). unfold sep, CRC_FR6pJ in *. clear - CfI Hc Rnx0 Rhv0 Rnh CI0. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A10. }
    { change (reg_get R1 11) with (getr R1 11). rewrite A11. reflexivity. }
    { change (reg_get R1 12) with (getr R1 12). rewrite A12, Hlen, Hn. reflexivity. }
    assert (Hbm : Forall (fun b => 0 <= b < 256) (map bv_unsigned d)).
    { apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (y & <- & _).
      pose proof (bv_unsigned_in_range _ y) as Ry. unfold bv_modulus in Ry. change (2 ^ Z.of_N 8) with 256 in Ry. exact Ry. }
    assert (EC0 : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = icrc32_upd (is_check s) (map bv_unsigned d))
      by (rewrite CkZAgree.crc32_z_agree by exact Hbm; reflexivity).
    set (A := icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)).
    assert (EC : CkModel.crc32_z_model (cv_I0 v + ir_next r) (is_check s) (map bv_unsigned d) = A).
    { rewrite EC0. subst A d. f_equal.
      pose proof (bZ_cbytes (ic_input c) (ir_next r) n) as HbZ. rewrite Hn in HbZ. apply HbZ.
      intros i Hi. apply Cinb. clear - Hi Hc Rnx0 Rhv0 Rnh. lia. }
    assert (HA32 : 0 <= A < 2 ^ 32) by (rewrite <- EC, EC0; apply icrc32_upd_range32; exact Hbm).
    rewrite EC in B10. change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6pJ in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6pJ, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P25 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl), (Hfr1 (8%bv : reg) eq_refl); exact G25).
    assert (P21 : getr R2 22 = zw (cv_S v + 168)) by (rewrite (Hfr2 (22%bv : reg) eq_refl), (Hfr1 (22%bv : reg) eq_refl); exact G21).
    assert (P24 : getr R2 25 = zw A6P_JTAB) by (rewrite (Hfr2 (25%bv : reg) eq_refl), (Hfr1 (25%bv : reg) eq_refl); exact G24).
    assert (P9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G9).
    assert (P18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (P22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G22).
    assert (P23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact G23).
    assert (P8 : getr R2 9 = zw (cv_I0 v + (ir_next r + copy))) by (rewrite (Hfr2 (9%bv : reg) eq_refl), (Hfr1 (9%bv : reg) eq_refl); exact G8).
    assert (P27 : getr R2 26 = zw copy) by (rewrite (Hfr2 (26%bv : reg) eq_refl), (Hfr1 (26%bv : reg) eq_refl); exact G27).
    assert (P19 : getr R2 20 = zw len) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact H19).
    assert (P26 : getr R2 27 = zw (ir_left r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl); exact A26).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 C16 C16b C32 C25 Mret.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x1234 .. + 0x1250: t4 := 30, t6 := 88(sp), ra := s10 (left), a1 := flush, a0 := ZP, check := the result *)
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 48%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
                (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat); (27, EVar 39%nat);
                (9, EAdd (EVar 43%nat) (EVar 45%nat)); (26, EVar 46%nat); (20, EVar 47%nat)]
      (ilSx [(addr! (AddrP.f_inflate + 0x1248))] []) 10%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 31); (47%nat, 256); (48%nat, 2 ^ 32)] v r
      [ir_next r + copy; copy; len; A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x122c))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "NMC2 LEFT" G end.
    set (M4 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    assert (Es1 : cm_s1 s c r copy = iset_check s A) by (unfold cm_s1; rewrite Hon0; reflexivity).
    rewrite Es1.
    assert (HM4 : LMEM v (mkW (iset_check s A) c r) M4).
    { apply (LMEM_store_scalar v C s c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R3, M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom)); [by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x122c))) mem3 s6p_rom)); [by_run Hms2|].
      subst M4. by_run Hms3. }
    split.
    { unfold CMX, LFIXc, INF_FRAME. reg_close HR3 Hfr3. }
    split; [exact HM4|]. split; [subst M4; retc_tower C HRC3|].
    split; [subst M4; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]|].
    change (is_check (iset_check s A)) with A. lia.
  Qed.
End NameArm.

Section ArmNAME.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  (** NAME's code from its entry *)
  Lemma arm_NAME_core : forall v s c r R M, ictx v ->
    is_mode s = NAME -> cv_hd v = 0 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x117c))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (arm_NAME (mkW s c r)) R' M' pc'.
  Proof using CRC CRCN ROMok.
    intros v s c r R M C Hmode Hhd Hck HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_ictx C. pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [F0 | F1].
    - (* FNAME clear *)
      rewrite (arm_NAME_skip_run s c r F0).
      destruct (nm_skip v C s c r R M F0 Hhd HM HF HV RI) as (R1 & Hms1 & HF1 & HV1).
      set (Ma := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
      set (M1 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
      assert (HMa : LMEM v (mkW (iset_length s 0) c r) Ma).
      { apply (LMEM_store_scalar v C s c r _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_length_h M (cv_S v) _ s 0 (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM1 : LMEM v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1).
      { apply (LMEM_store_scalar v C _ c r _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HRC1 : RETC v (mkW (iset_mode (iset_length s 0) COMMENT) c r) M1) by (subst M1 Ma; retc_tower C HRC).
      assert (HX1 : LX v (mkW (iset_mode (iset_length s 0) COMMENT) c r)).
      { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
      destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s 0) COMMENT) c r R1 M1 C eq_refl Hhd Hck HM1 HRC1 HX1 HF1 HV1 RI CI)
        as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s 0) COMMENT) c r) M M1); [| | exact HP2].
      { unfold same_blocks; cbn [w_s]. split; [reflexivity | split; reflexivity]. }
      cbn [w_r]. subst M1 Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0 | H1].
      + (* FNAME set, no input *)
        rewrite (arm_NAME_dry_run s c r F1 H0).
        destruct (nm_dry v C s c r R M F1 H0 HM HRC HF HV RI) as (R1 & Hms1 & HL1).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. split; [| apply MFRAME_refl].
        split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
      + (* the scan *)
        destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:Esz.
        rewrite (arm_NAME_scan_run s c r copy len F1 H1 Esz).
        destruct (nm_entry v C s c r R M F1 ltac:(lia) HM HF HV RI CI) as (R1 & Hms1 & HL1).
        destruct (nml_loop v C (Z.to_nat (ir_have r)) s c r 0 R1 M 0 HM Hhd RI CI ltac:(lia) ltac:(lia) HL1)
          as (R2 & Hms2 & HL2 & H19 & Hcp & Hln).
        rewrite Z.sub_0_r, <- scan_zero_sz, Esz in HL2, H19, Hcp, Hln. cbn [fst snd] in HL2, H19, Hcp, Hln.
        assert (Hc : 0 < copy <= ir_have r) by (clear - Hcp; lia).
        set (s1 := cm_s1 s c r copy). set (r1 := cm_r1 r copy).
        assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1h : is_havedict s1 = is_havedict s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (Es1d : is_head s1 = is_head s) by (subst s1; unfold cm_s1; destruct (hcrc_on s); reflexivity).
        assert (SB1 : same_blocks s s1) by (subst s1; unfold cm_s1, same_blocks; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
        assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
        assert (E1h : ir_have r1 = wrap32 (ir_have r - copy)) by reflexivity.
        rewrite wrap32_id in E1h by (clear - Hc Rhv0 Rnh Rnx0 CI0; lia).
        assert (RI1 : RINV (cv_NI v) (cv_NO v) r1).
        { unfold RINV. rewrite E1n, E1h. change (ir_put r1) with (ir_put r). change (ir_left r1) with (ir_left r).
          change (ir_in r1) with (ir_in r). change (ir_out r1) with (ir_out r). change (ir_bits r1) with (ir_bits r).
          change (ir_hold r1) with (ir_hold r). clear - Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Hc.
          repeat split; first [assumption | lia]. }
        assert (PRE : exists R3 M3,
                   msteps DPImg.psegs (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1200))) M s6p_rom) (mkst R3 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1248))) M3 s6p_rom)
                   /\ CMX v r copy len R3 /\ LMEM v (mkW s1 c r) M3 /\ RETC v (mkW s1 c r) M3
                   /\ MFRAME v (ir_put r) (ir_put r) M M3 /\ 0 <= is_check s1 < 2 ^ 64).
        { destruct (hcrc_on s) eqn:Hon.
          - exact (nmx_crc v C ROM ROMok CRC s c r copy len R2 M Hon Hc Hln Hwr Hck HM HRC RI CI HL2 H19).
          - destruct (nmx_nocrc v C s c r copy len R2 M Hon Hc Hln HM RI Hwr HL2 H19) as (R3 & Hms3 & HX3).
            assert (Es : s1 = s) by (subst s1; unfold cm_s1; rewrite Hon; reflexivity). rewrite Es.
            exists R3, M. split; [exact Hms3|]. split; [exact HX3|]. split; [exact HM|]. split; [exact HRC|].
            split; [apply MFRAME_refl | exact Hck]. }
        destruct PRE as (R3 & M3 & Hms3 & HX3 & HM3 & HRC3 & HF3 & Hck3).
        assert (HM3r : LMEM v (mkW s1 c r1) M3) by (apply (LMEM_regs v s1 c r c r1 M3 HM3); reflexivity).
        assert (HX1 : LX v (mkW s1 c r1)).
        { apply (LX_step0 v s c r s1 c r1 HX NH NB);
            first [ exact Es1w | exact Es1b | exact Es1f | rewrite Es1m; exact Xlive | reflexivity | exact Xret | exact Xmsg
                  | exact Es1h | rewrite Es1m, Es1k; exact Xbk | (rewrite Es1m; reflexivity) ]. }
        destruct (Z.eq_dec len 0) as [L0 | L1].
        * (* the name ends here: length := 0, COMMENT *)
          subst len. cbn [Z.eqb negb].
          destruct (nmx_ok v C s1 c r copy R3 M3 Hc HM3 RI HX3) as (R4 & Hms4 & HF4 & HV4).
          set (Ma := wbytes M3 (zw (cv_S v + 108)) (Z_to_le_bytes 4 0)) in *.
          set (M4 := wbytes Ma (zw (cv_S v + 8)) (Z_to_le_bytes 4 16187)) in *.
          assert (HMa : LMEM v (mkW (iset_length s1 0) c r1) Ma).
          { apply (LMEM_store_scalar v C s1 c r1 _ M3 108 _ HM3r); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_length_h M3 (cv_S v) _ s1 0 (lm_sc _ _ _ HM3r)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HM4 : LMEM v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4).
          { apply (LMEM_store_scalar v C _ c r1 _ Ma 8 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
            apply (is6p_upd_mode_h Ma (cv_S v) _ _ COMMENT (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
          assert (HRC4 : RETC v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M4) by (subst M4 Ma; retc_tower C HRC3).
          assert (HX4 : LX v (mkW (iset_mode (iset_length s1 0) COMMENT) c r1)).
          { apply (LX_step0 v s1 c r1 _ c r1 HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)); try reflexivity;
              first [exact Xret | exact Xmsg | live_mode_tac | bk_side]. }
          destruct (arm_COMMENT_core ROM ROMok CRC CRCN v (iset_mode (iset_length s1 0) COMMENT) c r1 R4 M4 C eq_refl
                      Hhd Hck3 HM4 HRC4 HX4 HF4 HV4 RI1 CI) as (R' & M' & pc' & Hms5 & HP5).
          exists R', M', pc'. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
            eapply msteps_trans; [exact Hms4 | exact Hms5]. }
          apply (arm_post_chain v (mkW s c r) (mkW (iset_mode (iset_length s1 0) COMMENT) c r1) M M4); [| | exact HP5].
          { cbn [w_s]. unfold same_blocks in *. change (is_self_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_self_blk s1).
            change (is_window_blk (iset_mode (iset_length s1 0) COMMENT)) with (is_window_blk s1).
            change (is_wbits (iset_mode (iset_length s1 0) COMMENT)) with (is_wbits s1). exact SB1. }
          cbn [w_r]. subst M4 Ma. change (ir_put r1) with (ir_put r).
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
          apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        * (* the name goes on: leave *)
          rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
          destruct (nmx_leave v C s1 c r copy len R3 M3 Hc ltac:(clear - Hln L1; lia) HM3 HRC3 RI HX3) as (R4 & Hms4 & HL4).
          exists R4, M3, pc6p_leave. split.
          { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
          cbn [arm_post w_r]. split; [reflexivity|]. split; [| exact HF3].
          split; [exact HM3r|]. split; [exact HX1|]. split; [exact SB1 | exact HL4].
  Qed.

  Theorem arm_NAME_sim : arm_stmt0 NAME.
  Proof using CRC CRCN ROMok.
    intros v w R M HD0 C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) NAME) with arm_NAME.
    change (arm6p_pc NAME) with (addr! (AddrP.f_inflate + 0x117c)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (arm_NAME_core v s c r R M C Hmode HD0 (hc_sr_check s SR) HM HRC HX HF HV RI CI).
  Qed.
End ArmNAME.
End FXG.
