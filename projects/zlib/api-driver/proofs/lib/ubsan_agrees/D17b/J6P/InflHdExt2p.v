(*         (P2-E13,           ): the P twin of                  (          /           , E13): EXTRA with a gz_header,
   after the memcpy, on the dsl plain image. memcpy returns to + 0x10fc, which reloads the flags with `lw` (sign-extended,
   unlike the `lwu` before the head check), a1 / a0 / t6 from the frame, ra := s0 (left) and t4 := 30 (exh_ret), then
   + 0x1114 as        's E12 twin. InflGzExt2p.ex_nocrc / InflGzExt3p.ex_crc take a2 = the zero-extended flags;
   ex_nocrc_g / ex_crc_g are the same walks for any a2 with the same bit 9 (their texts are        's, cut by
                              , a2 abstract). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun ZChkAdl InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6P Require Import InflGzChk0p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzComMp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom3p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExtMp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt1p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt2p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExt3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require CkZAgree.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdExt2p () := KReplay.lz_vm "#%7WI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00I47Corelib7Numbers7BinNums1Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sp=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!up/4Init9Datatypes6option!sH45Logic2eq!sb>4bool00C!wuf;!wu&Arms7hcrc_onK!tFA2!y=W4D17b3J6P9InflCtx6p4LMEM00K!z3s2iw01!v:g:!s|&Inv4RINVC!uni5cv_NI!ssoO!yZ83and00C56Stdlib6ZArith6BinInt1Z2le!|[>Z!vai!w_07is_wrap!ta>t!ta@2!s`<3pow!vp`!{n$GzExt1p3EXRC8!usVPropExec4getrK!~{D1K!w}74True01C!se@4BvWfC9!trU2E1:SymEx2Expr2zw!vq<4land!xrt8is_flags!{fj4LFIX!zhvr_have!z-=add!}xnP0!u9t6ir_put!v9xlef!t#yhold!t#xbits!wvnI0!ttxnext!#>M9x00I!#4AU6CatSim6msteps!#>qX!uz$2DP5DPImg5psegs!#5u`mkst!#56@7Z_to_bv!wz]D6P6Segs6p7s6p_rom!~'=sub!y3nsp!#52jcv_S!tgnZP!ssj8cv_flush!#=D?3!t<eRod6p8A6P_JTAB!v%nR0!ssj6ic_ret!{vW5Hoare6ret_ok!uRkic!z>m9IMG6P_TO!yNk9INF_FRAME!swj;INF_SCRATCH!~=<6modulo!w$n!|Wl4ic!~@mic!#:6Y!ss:P!ssoW!}to!ssqN!#<a8or0!uwk8ic!#6-$!svj7ic_TOT!tmk7cv!suo8ic_hook!#BOnfa!ssof!ssj6cv_opq!#5tjic_nofas!#D28!#O~$!#:Vno_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#UnY6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbel!#gca!sw,6lm_ro!#aQeRod6p;rod6p_clear!toj5lm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#9hU3J6S8ISLayout7is_ptrs!#n4u9iset_hea!#b8t3w_!#Fcnh!#gyj7lm_lens!#>GZMemRel5cells!#x[;3nat!#{n-!sE7!x<h6ZIface7arr_ge!#hGvs!vL%!wCmwork!tvx!t#[!tv68lm_codes!twt8is!t$]!#6S9winC!#{'7not!#39v_wind!#8ek5lm_in!w/vc_in!#rDv3w_c!x+no!tqyr!xhvc_outbuf!xhnz!#8skizs6p!thnf!#?=j8iframe!tkl7!yK%c!#:``4cell!y:t6ir!{7[!#7,9map_f!uaa6mapped!tcrZ!svrS!svrP!svrW!yCt5ir_in!#nZ;=pow_lt_mono_r!$<#<list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$>;>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$8]72eq!$8w3!$Bp21!t:A=!t:0C!y1<4find!v>I3!{x<>pow_pos_nonneg!sN<:pow!sJ&!|EB2K!|EM2!u5D5Psatz06!sOK!tLO1!}K@3!sD@2!}KF8!{FE!#O7<!$K7&2!skE7!tZF5!#7a_5IS6hp;is6p_wrap_!#vY`!$CD%Com1p:cell_lo1_4!#7]<mod!zc$bound!{x69SatDivModCZ_mod!zh&!{;C6eq_dec!#5H16Specif7sum!$Nw%!~G78eq_ind!#9<-5Lists7ListDef6Forall02I!#m6\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!#W/;app!t0d6NoVal!#I>`<InflArmLib6p4famA!uoeF0'K!x<j1K!$Y=?5Instr;branch_!sX&!$J_c4expr06!sok2!sok1!$M2eed!}@C1!|Oa9scs!|Pj=!t`%_of_rev!#?/73a!xao3!u%d7pins_ok!#DM<prod00I!u$j0K!t7A!#DkE3!#;^E3!smE4!#BBH!{&gvv!wnd8vb_goals!wo<3nat!$-Wa!#6Z/:bmod_range!s{nh!s{ww!s{,!wsd3vf1!wtef!wt&!sperg!xf&!#5;_6region!#?S[!t_,;symex!#MA$!#D\fExt1p4ilEx!#<q`9sym!$qQ%1!vJbsentry!#5J[!t_5!#Cia3run!w~e!uK$!t_%!#Cl;6length!t}a7regs_ok!sla6s_reg!|Oe6reg_i!v^e7changed!soesr_pi!#yM\!so%5sr_id!w%binv!wnd4s_pc!sia9mem!#B`_!v2+_log!${+=N00!$^/@;bv_unsigned!sPA5bv_eq!#[r9x01!#Pk76!#Pk$!$^A<eqb!}R<4and!sD>negb!tC85proj!$qj<7eqb_neq!#T,'4Bool!s'$>negb_false_iff!#Sv>b_eq!#MYj5!xt[!#l2$<cell_read_at!w1=mul!uG=of_n!sc>9mod_small!#W[5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB!y[$ff!sLB5mkrel!#X18!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!$iG_3rdn!#_^C1!%-e:?!s<26BvBase=bytes_le_to_Z!#8Kd!#CU%!|:a!#CT&!#RXa7flat_ok!#[;<sn!#9Ybsok!t0@fs!#S}d4RVal".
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

Lemma exh_land_mod_k : forall a k m, 0 <= k -> 0 <= m < 2 ^ k -> Z.land (a mod 2 ^ k) m = Z.land a m.
Proof using.
  intros a k m Hk Hm. rewrite <- (Z.land_ones a k) by lia. rewrite <- Z.land_assoc, (Z.land_comm (Z.ones k) m), Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
(** bit 9 of the sign-extended flags word *)
Lemma exh_land512_sz : forall f, Z.land (szwrap 32 (f mod 2 ^ 32) mod 2 ^ 64) 512 = Z.land f 512.
Proof using.
  intros f. rewrite <- (exh_land_mod_k _ 32 512) by lia.
  rewrite Z.mod_mod_divide by (exists (2 ^ 32); reflexivity).
  rewrite szwrap_eqm by lia. rewrite Z.mod_mod by lia. apply exh_land_mod_k; lia.
Qed.

Section ExtRet.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac reg_close HR1 Hfr :=
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ =>
              let G := fresh "G" in symex_reg HR1 n as G; rewrite G; rewrite ?szwrap32_small by lia;
              first [ reflexivity | apply zw_neg_mod | f_equal; lia
                    | (change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity)
                    | match goal with |- ?GG => idtac "EXP REG" GG end ] end
          | match goal with |- ?GG => idtac "EXP CLOSE LEFT" GG end ].

  (** EXRc's registers as pins (gp / tp by the frame) *)
  Definition exc_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
     (20, ELit 16209); (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (9, EVar 39%nat); (23, EVar 40%nat);
     (24, EVar 41%nat); (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EVar 45%nat)].

  (** memcpy's return point + 0x10fc .. + 0x1114: a2 := the flags (`lw`), a1 / a0 / t6 from the frame, ra := s0,
      t4 := 30 *)
  Lemma exh_ret : forall s c r copy R M,
    LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 < copy < 2 ^ 31 -> EXRc v r copy R ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10f4))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom)
      /\ EXR v r copy R1 /\ getr R1 12 = zw (szwrap 32 (is_flags s mod 2 ^ 32)).
  Proof using C.
    intros s c r copy R M HM RI Hc HL.
    destruct HL as (G2 & G25 & G21 & G24 & G19 & G3 & G4 & G9 & G18 & G8 & G22 & G23 & G26 & G27). unfold INF_FRAME in G2.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    (* zlib 1.4 (                 ): + 0x10f4 `lw a2,28(s0)`, then `ld a0,96(sp)` BEFORE `ld a1,104(sp)` *)
    arm_symexP_open exc_pins ilEx 10%nat (@nil bool)
      [RVal (EVar 46%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 18446744073709535436)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10f4))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXRT LEFT" G end.
    exists R1. split; [by_run Hms|]. unfold EXR, LFIX, INF_FRAME. reg_close HR1 Hfr.
  Qed.

  (** InflGzExt2p.ex_nocrc with a2 = any F with the flags' bit 9 *)
  Lemma ex_nocrc_g : forall s c r copy R M F,
    hcrc_on s = false -> LMEM v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> 0 <= is_wrap s < 8 -> 0 < copy < 2 ^ 31 ->
    EXR v r copy R -> getr R 12 = zw F -> 0 <= F < 2 ^ 64 -> Z.land F 512 = Z.land (is_flags s) 512 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M s6p_rom)
      /\ EXR v r copy R1.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdExt2p ()) [] "#2Zdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g001Qg002jg004CS10g004ag005MS11g005kS12g006PS13g0075S14O1O1S15O1S16g007ZS17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g008=S1@Q!sv&!sX$AO1S1BO1pB1000Q!tr$8_S1Cg0099S1Dg009Yf6O1g00;1S1EO3g00;Qp,1vg00<_S1Ff7f6f5O3f2!sC$>5S1Gg00?IS1Hp,1v!sc$@VS1I!s4%f6!sN$AcS1Jg00B>S1Kg00BZS1Lg00C8S1Mf9O1O2g00DQS1NQ!s7%g00DmS1O!u3&PO2O2Q1JQ1NQ1Lf7O2S1QQ1Nf7g00EKS1RQ1O!vH/S!s6$2!s%-!s?&TO1S1UO1S1VO1S1WO2S1XO2S1Y!tR$EhS1Zp,1vf9f8f7O4Q1C!vp%G5S1[f8g00H7S1\Q16!tA'3!t-/]O1S1^O1S1_g00HZS1`g00I6S1a!sY$_O2dO3!t:$IYS1bf6O1O3!uQ$K!uQ+c!uQ$Q1RQ!u?&!xS$dO2S1e!v$%C!x/%J^S1ff8!tX-3!sS$O1S1gO1S1hO1S1iO2Q1fg00K<S1jf>O1Q1iO2!tE$g00LVS1k!uj$;!w'&CQ1>Q1[f;Q!u_02Q!z@%lO1S1mO1S1nQ1`O3S1oO2Q1bg00MbS1pf=O1!uL+!sr72Q1l!ts%q!sg&r!sg'O;S1sg00OXS1t!yi+PeS1u!s}$2!t#@4O1!sw&v!sw'R=S1w!t`G2Q!}B%xO1S1yO1S1z!sr&{!sr'SVS1|!srD3Q!xo%}O1S1~!sj%20!sj'ToS21!t^J]O1S22O1S23O1S24!sr&5!sr$Q!vF$VHS26!vF+WUS27!vF/!tn9!sz%8O1S29!sz&:!sz$f<O1O3O2!s$,g00XnS2;Q1?!s%$Jg00YHS2<g00ZLS2=g00[TS2>p,2fxf=g00\VS2?Q1=!|-12!s/-2!s;79O1S2@!v6$1O1S2A!s1'!s$/S2BO2S2Cf<g00]<S2DO5Q!tK'0Q!tF3!tL2!s2$!t#;EO2S2Ff<Q2DO5O3Q!~f&?f>f0O4O2i202R1pB0120O2f3Q!|C&=!|C2>Q!{u&Q1pf!uF%3!sG3r!x0'Q!{K'Q1u!sS$2!sU7!{3%Q1w!sv;!z`%Q1|!sG:!z=&Q21!sG;!yj+Q!ye'Q27!t`/!sR-!yB&?!yB3!sz0?!u}/A!tC6?!u};A!u}8?!u}/!sv:!u},!sG9!u}-!sG:!u}9A!u}5?!u}+@!u}1Q!|:-Q2<Q2=!z^+AQ2Cf@Q!zr3F!s:&!z2,CfB!z2%!z++0!tH,A!vw/C!u=6B!vw;D!vw8B!vw/D!sv9!vw,!sG9!vw-!sG:!vw9D!vw5B!vw+C!vw2!sx/C!uZ;E!uZ8C!uZ/E!tp6C!uZ/!sG9!uZ-!sG:!uZ9E!uZ5C!uZ+D!uZ/!yQ>EQ2CfD!yQ6D!yQ2GfF!yQ=E!vT;G!vT8F!vT/H!uj6F!vT/!sG9!vT-!sG:!vT9H!vT5F!vT+G!vT0!sv/G!u%/I!t?6G!u%/!sG9!u%-!sG:!u%9I!u%5G!u%+H!u%,!xU>IQ2CfH!xU6H!xU2KfJ!xU=I!u{/K!u96J!u{/L!sG8!u{-!sG:!u{9L!u{5J!u{+K!u{-!st/K!t^/M!t=6K!t^/!sG:!t^9M!t^5K!t^+L!t^'!wY>MQ2CfL!wY6L!wY2OfN!wY=M!uX/O!u76N!uX/P!sG9!uX9P!uX5N!uX+O!uX+!sr/O!t;/Q!t;6O!t;;Q!t;5O!t;+P!t;%!vk>QQ2CfP!vk6P!vk2SfR!vk=Q!u5/S!u56R!u5;T!u55R!u5+S!u5&!sp/S!sp;U!sp5S!sp+T!s?$!u}=UQ2CfT!u}6T!u}2WfV!u}=U!tj;W!tj5V!tj+WO1O3fI!#F<&W!ug2X!#JG&S!#J7%G!s]$g00^HS2Hg00^eS2!#U5%!#H833Q1TO1S2JO1S2KO1O1S2LO1S2MO1S2NO2S2OO1S2P!ww2!tD+P!tD&Q!tD'`2S2R!t<%O1S2S!s_;!tW%5O1S2!tP$U!so&V!so'a>S2W!so,X!so>xO1S2Y!sg&Z!sg'bKS2[!sg,\!tXA!sj$]O1S2^!so&_!wr,R!v]72Q!u0%`!{7$!t2$aO2S2bO1S2c!t<;W!t+&d!tu'c[!#Le,!#Lk31VO1S2eO1S2f!t6'!t>,gO1S2h!uO>2Q2J!sQ%i!tF&j!uL&!u@%U!sC%kO1S2l!sn@1^O1S2mO1S2!#VC%2!#VC'd9S2p!~34!w#1!vJ%qO1S2r!sf&s!tY,2!vv0!v|&!ug6tO1S2u!twA4O1!#VT&2vO2Q1[g00eIS2w!}$'vO2S2x!|}/!si/8O1S2y!sg&z!sg$Q!sb,zO2S2{!#M^0!#>eCZQ2CfY!#3F5Y!#3F1\f[!#3F<ZQ!~;$!}C4[Q!}5$!|z4[Q!|\$!|I4[Q!|3$!{x4[Q!{Z$!zz4[Q!zl$!z#4[Q!yd$!yO4[Q!y1&Q!y+6[Q!xf$!x34[!w]$Q!w]1[!w6$Q!w6:!se/\!uz:\!uz:\!uz:\!uz:\!uz:\!uz:\!uz?\!uz:\!uz7\!uz=!z0>^Q2Cf]!z06]!z02`f_!z0=^!vt:_!vt:_!vt:_!vt:_!vt:_!vt:_!vt?_!vt:_!vt7_!vt>!sc/`!u`:`!u`:`!u`:`!u`:`!u`:`!u`?`!u`:`!u`7`!u`;!yT>bQ2Cfa!yT6a!yT2dfc!yT=b!vZ:c!vZ:c!vZ:c!vZ:c!vZ:c!vZ?c!vZ:c!vZ7c!vZ<!sa/d!uF:d!uF:d!uF:d!uF:d!uF?d!uF:d!uF7d!uF9!xx>fQ2Cfe!xx6e!xx2hfg!xx=f!v@:g!v@:g!v@:g!v@:g!v@?g!v@:g!v@7g!v@:!s_/h!u+:h!u+:h!u+:h!u+?h!u+:h!u+7h!u+7!xD>jQ2Cfi!xD6i!xD2lfk!xD=j!u~:k!u~:k!u~:k!u~?k!u~:k!u~7k!u~8!s]/l!tj:l!tj:l!tj?l!tj:l!tj7l!tj5!wh>nQ2Cfm!wh6m!wh2pfo!wh=n!ud:o!ud:o!ud?o!ud:o!ud7o!ud6!s[/p!tP:p!tP?p!tP:p!tP7p!tP3!w4>rQ2Cfq!w46q!w42tfs!w4=r!uJ:s!uJ?s!uJ:s!uJ7s!uJ4!sY/t!t6?t!t6:t!t67t!t61!vX>vQ2Cfu!vX6u!vX2xfw!vX=v!u0?w!u0:w!u07w!u02!sW/x!so:x!so7x!so/!uw>zQ2Cfy!uw6y!uw2|f{!uw=z!ti:{!ti7{!ti0!sU/|!sU7|!sU,!u>>~Q2Cf}!u>6}!u>1p+01Ap+01@!uD=~!tU6!sY$!tX,g00fV!sv$,1CO2g00gd!#So/!$+R2Q!$0^%!s7%!$0c%O1g00he!sn,!v+$KQ1s!$&K$j2g00kCS2|!t1$lTS2}O2Q!#^M&!sV&N!s7+!$18+!#Yi$~O2S30O!$16+mgS31Q!#_5/:O1S32O2S33Q1LO3S34O2S35!t@$nG!tj2NQ1LQ!#]n'2S36!s='s!s=+!tN$LO1S37O2Q!tN,Q31!sJ-PO2S38!tA&9O2S3:!tA$oT!tA8R!tA,;!tA-!#]p913Q2M!#Yq/3<O2S3=!t]3!sf'!ux%>!t]&?O2S3@O2g010`!t]86!t],A!t]-!#dC&!$9T&!uv&S3B!xH&2y!sB-S3C!s_$!s7&Q1XO2S3DO!tZ$E!tM$1m!tM7!#vI&O2S3F!tM,!#v`+I!tM2G!yo'L!sB-S3H!s_$I!tM-O2S3IO2S3J!tM$3:p!zZ4Lg014GS3K!t2+!tO+!s:'g015TS3L!tT0g016a!~M'0Q!sD'!w9&M!s='K!s=-!t&&!um'!sw-1K!sg-!{[%z!#9I,!sU%!tp-!x_'!t,+3!sQ$L!#BG-g017;!uf6Q!#e]'2S3N!x4$!s7&!z5$]O1S3OO2S3P!sj$8K!vR99ZS3Q!t`,NQ!s4'Q!$;k$g01:i!sa2!sd,<9S3R!sd0R!sd0!sU2=FS3S!sU0S!sU5!sR&>SS3T!sR0T!sR0!tk&?a!tk,g01A2S3Ug01AN!s=0B\S3V!~E,37!s<$Cj!uO-3V!}--<!sF$E8!uo/!{J%!|5-W!sZ$!|k5!$DJ$g01FF!sf5!{N-XQ3V!|+7!sf+GT!tn1!y=,!z1+g01Hb!ua0J1S3YQ2H!s%$!|S'2|O2S3ZQ2}O2S3[!~t$|!s4&\!v604g01K3!tF/YQ3[Q3\!v<04g01LB!sL/W!sO-!v144!uI+MQ!s[/X!s[,!u~5!s[,N`!t^7!v+54g01Oo!sR1!uR-!u84Q>!sR>!u;5g01RM!sX=!u86g01S\!sX=!u89Tkp!vv3!u/-!v|@V!#5o-!v|%!sa/!w&?WI!tv2!s^-!tv9XX!sX2!tg3!v0:Ygp!uV4!sa4!tA6!ty+[6p!u\3!t84!sg@\E!sg-1K!#@7512Q1y!#=8$]O2S3^!|i$]!#>C/KQ3=Q3[!s@$^ep,1vQ1Fp+01fp+01ep+01dO3p+01ap+01^!us$`!s7%O1g01aF!s[-g!s`,O3S3_p+01bp+01_!s^$bS!s7$!w]+g01cc!yc-!#9K'S3`g01dng01fIS3aQ3_!sT$g^S3b!sK'!sy$hk!tM-h!tR,O3S3cp+01!s'$`!sR$j:S3dQ2=!s=$Q2bQ1Sg01k>S3eQ3eg01k]S3f!vO%g!#A,03Q2q!s?%h!#A'$g01l<S3iQ10g01mOS3jQ3aQ3c!sE$2O7g01nh!tj-i!to,O3S3kp+01dp!ve$4Q!te+d!#BXBm!#BX-O2Q1SQ!tz51mO1S3l!sM'Q!tu&207!tr$k!tr,21P!tr-j!tw,O3S3mp!xq'b!tr/e!trB12Q!#{?+!tw+2yQ!w,$Q3gO1S3nO1S3o!sd-!$Hd-]!sd1!u6+2`S3p!u9$m!u9-4:!u9-k!u>,!zu%!zL$cO4g025HS3qQ3MO1S3r!uF,g!#AO,!#Jr%3eQ3f!},-!tP+5aQ3a!t9&l!t>,O3S3s!ta'!}X'27<!tg$3sp!zU'd!vf/g!#38,!tF2!#3H+!tF&8IS3tg029cS3uQ!t:,g02;8!uu-m!tg,O3S3vp!z3'e!tH/h!#3q,!tH3ug02<FS3wQ3v!wC0=[Q3u!s;&!tI&?6!tI-n!tN,O3S3xp!yb'f!wC$@Cp,!#P1$i!sn$xO1O3g02A!z?/o!so,!x+%!x8$g!sg$B]!sg'jO2g02Cm!s_,20!sd,O3S3yp!wa'h!sb$E<S3z!us&kQ1sQ3ZQ1OQ!~'$2!zV'!s%%oO1S3{O1S3|O1S3}O1S3~g02F?S40Q3wQ3y!ux$5g02GW!tQ-1!tV,!u2%!wM$i!tN$HgS41!s:$!#>5$!up$Il!sd-2!si,!sd%!vh$jO4Q!s_%m!#@n/3g02K<!se-3!sj,!se%!vc$k!se+n!#>u/3g02LL!se-4!sj,!se%!vi$l!se+o!#;L53g02M\!sk-5!sp,!sk$!v'%mO4Q3r!sn%2!#:p63!|>%!u[%1G!#<g,!t8&!s}$!#XK%!#JR$7!t=$O1!#Jg-1p!s;1CQ10Q1s!sS,!sH1!#?]&!s}-1u!s}7w!s}9!sS+!sH1I!s}0!#Up$2NlS42!sU+!tH1!t6%!si'Q40!ss-K!s5,!#H#,!tl+2H!sF/!tT/!u?2!vV+1!s>-N!s5,Q1d!#K~/Q1|!sO0!s5+!#?A%!sn-!s$9!#\:<!s_$Q2Cp+024!#\@4!s=,!#\C-!x1%6!#\C4!x|-7!x|78!x|:8!x|+8!x|B8!x|78!x|:8!wN+8!x|;Q!xw%8!xw@8!xw+8!xw18!xwB!tO4!u:2!xw18!xw18!xw<8!xw18!xw28!xw>!wW29!wW:9!wW+9!wWB9!wW79!wW:9!v-+9!wWB9!wW@9!wW+9!wW19!wWB!tO4!u:2!wW19!wW19!wW<9!wW19!wW29!wW;!}NA9!}N&8!}N98!}N5;p+02:!}N:!x>%;!x`:<!x`+<!x`B<!x`7<!x`:<!w7+<!x`B<!x`@<!x`+<!x`1<!x`B!tO4!u:2!x`1<!x`1<!x`<<!x`1<!x`2<!x`<!w@5=!w@+=!w@B=!w@7=!w@:=!uo+=!w@B=!w@@=!w@+=!w@1=!w@B!tO4!u:2!w@1=!w@1=!w@<=!w@1=!w@2=!w@9!|xA=!|x&<!|x9<!|x5?p+02>!#pe7!xI-?!xI+?!xIB@!xI7@!xI:@!vx+@!xIB@!xI@@!xI+@!xI1@!xIB!tO4!u:2!xI1@!xI1@!xI<@!xI1@!xI2@!xI:!vi2A!vi7A!vi:A!u@+A!viBA!vi@A!vi+A!vi1A!viB!tO4!u:2!vi1A!vi1A!vi<A!vi1A!vi2A!vi7!|2AA!|2&@!|29@!|25!sU$B!#:+:!u^$C!wr7D!wr:D!vI+D!wrBD!wr@D!wr+D!wr1D!wrB!tO4u!t}1!wr1D!wr1D!wr<D!wr1D!wr2D!wr8!vR2E!vR:E!u%+E!vRBE!vR@E!vR+E!vR1E!vRB!tO4u!t}1!vR1E!vR1E!vR<E!vR1E!vR2E!vR5!{DAE!{D&D!{D9D!{D5Gp+02F!{D;!uh$G!w[:H!v2+H!w[BH!w[@H!w[+H!w[1H!w[B!tO4u!s2-!w[4H!w[1H!w[<H!w[1H!w[2H!w[6!v;5I!tj+I!v;BI!v;@I!v;+I!v;1I!v;B!tO4u!s2-!v;4I!v;1I!v;<I!v;1I!v;2I!v;3!znAI!zn&H!zn9H!zn5Kp+02J!#@@<!u]%K!us+K!wDBL!wD@L!wD+L!wD1L!wDBL!tO+L!wD-L!wD:L!wD1L!wD<L!wD1L!wD2L!wD4!ud2M!ud@M!ud+M!ud1M!udBM!ud+M!ud-M!ud:M!ud1M!ud<M!ud1M!ud2M!ud1!z$AM!z$&L!z$9L!z$5Op+02!$vn8!vm'O!vm@P!vm+P!vm1P!vmBP!vm+P!vm-P!vm:P!vm1P!vm<P!vm1P!vm2P!vm2!uD2Q!uD+Q!uD1Q!uDBQ!uD+Q!uD-Q!uD:Q!uD1Q!uD<Q!uD1Q!uD2Q!uD/!y1AQ!y1&P!y19P!y15Sp+02!$y45!vM-S!vM+S!vM1S!vMBT!vM+T!vM-T!vM:T!vM1T!vM<T!vM1T!vM2T!vM0!ta2U!ta+U!ta-U!ta:U!ta1U!ta<U!ta1U!ta2U!ta,!x-AU!x-&T!x-9T!x-5Wp+02!${=5!uj-W!uj+W!uj-W!uj:X!uj1X!uj<X!uj1X!uj2X!uj-!t45Y!t41Y!t4<Y!t41Y!t42Y!t4'!vvAY!vv&X!vv9X!vv5[p+02Z!{~;!u='[!u=1[!u=<\!u=1\!u=2\!u='g02PC!s>,]!sw$g02PjS43g02QJS44O1g02R6S45Q!s3'VS46Q10!s3$S4S47!s3+RS48g02T6S49!s;'TaS4:g02U@S4;Q4;g02U`S4<g02V@S4=!#qK$VkS4>Q10!$Im+g02WNS4?Q!s>&SO2S4@O4g02X5S4AO7g02XUQ!t8&Q4<O2S4Bg02Y7f0f2g02YiS4CQ1Dg02ZCS4DO2S4EQ1!s9'cf0f2O2Q4DO3dg02[O!t7$Lf1O3O4S4Fi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!w9$!$L5&SO2f0i247__arith!sI$4Q43!ve$Q!vm&Q!vh&Q!vc&Q48!uG,:Q!vO$Q4<Q!vE$!v$'LO2S4Gg02[nS4H!s<'dO2S4IO4Q4AO7Q4BQ4F!u-%!tz%!tq'!y>%!sS$Jf0!td%O5!ym,!xt%!yV&!yL-^!yk%e!$>I+2\US4K!sH4!$?9$!wt$L!z~0_!sF/!t$-`!zN%!#yn%!%]Z%K!sl,MQ3Ug02]=S4N!s\,aO1f1O3pB0000i252Ha!|I$5Q!sW$!sh'R!sX0!t60!sR$!u6$!v,%OQ4LQ4!$JW'e!ta1S4P!t$&!tT%1d!tM,!tG%S4Q!tJ1e!t;1S4R!wo$!%`0$2]aS4SQ44g02^AS4Tg02^mS4U!sD%_VS4VQ10Q3{O2S4WQ!s?$Q!s:&nO2!s1'fO2S4XO3O3g02`?S4YO2!y|'O3Q!}m,`kS4Z!t'%aIS4[Q1!{d$S4\f1Q!s5%3O2S4]O4Q!~1,agS4^!zQ9!s=:!{#>g02bKS4_!uz$!%``%2S4`Q4?Q!zy+S4ag02bnS4bQ4;!{yD!ss%2!ss+cQ4?g02cPS4d!sG$@Q1=O3S4e!t-&O8Q!t$+!u98g02d3S4f!uUTQ4GQ4H!ta'4O2S4g!uK+h!saBg!u{$c!ts'7!tsBQ!tn^`!#3''a!t6/!sw:!u/I!v|'S4iO7O8O8O8!#42:i264__x!%Yf$6i274__x!#;>$7i284__x3!s4$8!|=+Q1Nf!#4E$S4jQ1Nf3!|l$S4k!#36&!#;H%f!xr$l!sV$f3!#;c/!{D%m!sd&!#<#'4mQ4k!~I1!}k-6!s+$7!s+$8f0!#3V/c!z/%n!s5,!#<_%cO1f5f6f7O6!#6^$i296__sat!#6n$9i2:!s6%!v6%:i2;!s6%!v@%;i2<!s6%3!s6$<i2=1H!s1$=!#>&2]!#>&0]O!$S&+2dWp+02[!$32,`p+02`Q!$BS&fhO6Q!$6H&2!$N@$!$[,/4oQ3oQ1M!#7M&5g02efp+02\Q4!s?'aO1f0O4!so,!sB$!$9x'!sJ'!sc$g:Q1jp+02b!#?{'1OQ1;O1S4pO2S4qQ!#9I-`!uT$!#9>1a!#9>9b!#9>5!#7X-!wm+!#7_2!#7\/4n!#7\0g02gaS4r!$H_+!v8%s!tb'!#KZ'!s7&!sE%t!s4'3!#9=2u!uX'~O2S4v!uT-~!uM+30!s\3w!uA1~!#9s4x!u=0!sh0!sF$y!tF&!w-%z!tF,4p!tF+4qO2S4{!tI1|!tI04p!tI5}!v`1!sk$~!tL050!tL&3]O2S51!tL,3]!ul,^!ul252!tI03]!tI453!ul1^!ul254Q4OQ4PQ4QQ4R!#>,&WO2S55!tR,1W!yg,X!tR36!#>50W!tR57!#>50X!tR38Q4r!|g259!xc'!$]@'S5:Q!yM,>!tU3;!sk$!$g:/5<!sk'!$h4+5=!tU'P!zP,8!ss3>!#E^aGQ4?Q!#<N+1!}x$O3!#ESB4{!#EH&i2>7__sat65!s7$>i2?!s7&!#62$?i2@!s7&7!s7$@i2A!s7&8!s7$Ai2B!s7&9!s7$Bi2C!s7%7!t4%Ci2D!s7&!tV%Di2E!s7&!ta%Ei2F!s7&!#6i$Fi2G!s7&4!s7$Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%L!#^3%!wd%1!#5i,!|J$5?!zM%5?!s6$O2g02hRQ1f!sO&cO!%x4$S5@Q1L!sE$i2S5A!#_J%!s<%3S5BQ3qQ5BO1O2Q!sD+!sl+d!sl&!sS&C!sS$CO1!#R;@b!#R;%a!#R;8a!#R;4d!u%$!#hH:!t\'e!t\1Dg02iRS5E!sK0f!uo+F!s>$CQ10f0!sY&Gi2M1z!t0$Mf0Q1fp+02`!sV&Hp+02WO6!vA'H!s[$g02j0S5Ig02jQS5Jg02kZS5K!#:f%bg02laS5L!u8$g02mfS5M!{[$SQ10Q2O!s/'!~:'!s5&W!s51[!s50!$+@$e!s6,t!sE1u!sE2w!s62|!s61!#:t$!s6,!#Y}$!sF-6!t[17!sE0!wg$!s1,aQ43!~S$O3!s$?g02nCS5N!s0$oKS5O!wd$p+02gO2g030ZS5PO4S5QO3S5Rg031_S5SQ4Dg032hS5Tg033ZS5Ug034cS5V!$Nt0!s%~!s%-~O1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}g035lS5~Q1iO1O2S60Q5~Q1LO1O4S61Q43Q5JO1!}#'g0375S62Q5QQ60O2Q!s1%!sY'2O3eQ!{f,!sL$1O4eg038:S63Q5JQ5RO2O6g038[S64!sQ/4SQ5JQ!tC,O3S65O4S66eQ66g039cS67!sj$!t1'cQ!|l%dQ!|gkf!|gAf!|g2f!|g2f!|g2f!|g2f!|gAf!|g/e!s1,b!|gIQ5NO3Q!|]%gp+02hO2S68Q!|[$69O3Q65f0O4Q!w?+cQ69Q!w+%:eQ6:g03;2S6;!x]$!%&l%2eQ2GO2S6<!%Uh3!sD&QO2S6=Q2SO3S6>!sG6VO2S6?Q2XO3S6@!sG6ZO2S6AQ2\O3S6B!sG6_O2S6CQ2cO3S6D!sG6dO2S6EQ2hO3S6F!sG6jO2S6GQ2lO3S6H!sG6oO2S6IQ!%]J+!$cO-!%[~12Q!$e#+!s$3S6JO1S6KO3S6L!t66sO2S6MQ2uO3S6N!sG51!tW$O!tW$!zR$g!s~$3S6P!sS6rO2S6Q!sS$!%w`/!s_'2!sa%R!sa6vO2S6S!sa$w!t60T!sS6{O2S6U!sS$|!sS0V!uY60O2S6WQ1b!{m&!sS+X!sS65O2S6YQ!%h|3!u82Z!sa6:O2S6[Q1bp!|K%O3S6\!u36!%2A$_!%_Q$6]O2S6^!s\&c!s\%_Q3UO2S6`O2S6aO2S6bO2S6cO2S6!yq$eO2S6fO2S6gO2S6!|h$iO2S6!yn$kO2S6lO2S6mO2S6nO2p+02:Q6;Q6>Q6np+026!s4$@Q6mp+022!s4$BQ6l!$_x$6;Q6DQ6!$gh$!s4$FQ6jp+01f!s4$HQ6ip+01b!s4$LQ6hp+01^!s4$NQ6gp+01Z!s4$PQ6fp+02S!s4$RQ6ep+02O!s4$TQ6dp+02K!s4$VQ6cp+02G!s4$XQ6!v0$C!s4$ZQ6ap+02?!s4$\Q6`p+02>!s4$_Q3Up+02\Q1`O4!s$C!wV,6<Q1bQ62!#7\%e!#7\kg!#7\@g!#7\1g!#7\1g!#7\1g!#7\1g!#7\@g!#7\-f!s1,c!#7\Thp+02!ym$o!#7\%pQ5VQ5nO1S6q!&&h26=!vn&!sL&oO1S6r!sL4?!sL1pO1S6s!sL4A!sL1qO1S6t!sL4C!sL+g03;MS6uQ6rQ5~Q!#YN$S6v!sY4E!t#-~Q2gO1S6w!sL4G!sL1kO1S6x!sL4I!sL0!#6g$y!sL4M!sr1tO1S6z!sL4O!ug1rO1S6{!sL4Q!sL,6u!sO$sO1!s-$t!ug%|!sY4S!t#1uO1S6}!sL4U!sL1vO1S6~!sL4W!sL1wO1S70!sL4Y!ts4y!ts&z!ts$71!sY4[!t#1{O1S72!sL4^!sL-!u9'3U!#{s&!s$=S73eQ73eg03<VS74Q6!#K}$Q4Sg03=_S75!#D}$>?S76O2S77g03?HS78Q10Q76Q1SQ6qO4Q4SQ77Q!s=,PQ6r!s=52UQ6s!s=6YQ6t!s=6^Q6v!t&6WQ6w!sT6iQ6x!s=6nQ6y!s=6rQ6z!t&6nQ6{!s=6qQ6|!s=6!#xU%6}!sB6zQ6~!s=6~Q70!t]64Q71!s=69Q72!sk6_Q5!tA$3Q77O!#4fAO3O3S79O3S7:eQ7:Q6!%Cv$!#\B$OO2S7;Q1NQ2O!#B/3!s%~!s%^h!#CN17<O1!s$?S7=O1S7>!sLA!s$CS7?O1S7@O2S7AO2S7!#F}$JQ5:!v\$!#;T&!sH%CO2S7D!sH'=!sH$W!sH0EO2S7!#G#$JQ3N!sH$!%A<-TO1S7GO2S7HO2S7I!sP&!#a,%!}]$h!#3;$!#zj$!s8'Q1OQ!ug%KO2S7LO2S7M!sc1!%Fk+7!tF$!#<{'!th%!y%$P!sY1u!t>-Q!sZ$!s8'Q!t6%RO2S7S!s[1w!s[-T!s[$w!s[1UO2S7V!s[1|!s[-W!#oY+!uP&13Q7?!wU%XO2S7YO2S7Z!sh0!#>Z$!sh&[Q!$%%'h!$%%%S7\O2S7]!s[0!#?#$!s[&^Q1N!s8,!tz&_O2S7`!t81!%K{+7a!t7$6!vg0bO2S7c!sY17!t6-d!sZ$7!t61eO2S7f!s[/p!#Yg$S7gQ1N!s3$!sQ&hO2S7i!sQ3!uY$j!sQ&dQ!vF%kO2S7l!#Gc$7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2Q6;Q7;Q7A!#q{/!uJ&z!#q~2!#WW$7{Q!#r%4jO!#r%3S7|!#r+5k!#r+4S7}!$+1;k!tA%~!#kh180Q4sQ4uQ4r!#bH%mO!#eb%81!sm'!s>'O2Q4~!#f:2o!sV&!u&282Q4vQ4wQ4xQ4yQ4zQ4|Q4}Q50Q51Q52Q53Q!#na155Q56Q57Q58Q59Q5;Q5<Q5>p-0Q10!#k}4[Q10f1O2S83!#l&+!#~pkg03?hS84Q10Q!s+%!$6c+!#77F!%:C$3!#6>A85O2!t#&2NO2S86O3!t77}!sX,7O2O3S88Q4HQ!$&C'g03@KS89!uF7f3O6S8:!$$~-!$%`Cg03@o!s4$gQ86O3S8;O!$+r+!#oJ8!$$c&N4__p!$$q$NS8<!x,&!}D&sQ1sQ85!ud$Q87O2S8=f0O2f!#y<+2Hf1!v+&!#ri-!$#x&NS8?f0Q35!#yv'p!%BD$!tT$!#ny$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!uD%G!s+$!$#T$I!s+$J!s+$K!s+$Li2O!#o1$8!#pr$OQ7zQ7|Q7}Q!|T+81Q!{_p!{b:!{X\8:!$/dXg!#uL22eO1O3S8@!y,&Q!z::4O6S8!$1L1!t8?8;Q!$@F'7@O2S8B!z7J!z/%i2P4__p!#p}$PS8C!vc,1Jf1!zE$Nf0Q30O2f2O2!#su$8>!t;$!z&5!s+$PS8Df0Q34Q1KQ8=!$%-,S8E!zD2!z>%!zD~!s+$OO4Q6;Q7DQ7yQ6;Q5:Q7C!zM~!zM'!zJp!#|VF!#56&Q8:O7S8F!y[,h!x~IS8G!#4/,NQ1L!#3t&S8HQ4l!#3e6If0Q3@!#F<'p+01c!#3e~!#3e$!s+$!#3Z~!#3Z~!#3ZU!#<C%g!~K&3<O2O3Q4?Q!#3Z,AO7O7S8J!#:XIg!se$!#37&S8K!y:I!#32&L!#326Q1sf!tl%!#3:,S8M!$<F$!#4Q$N!#3?<Of0Q3?Q3;!ye2!#3-~!#3-4FQ7xQ6;Q5=Q7E!yy~!yy$Q8GQ!|R%:!#OF'p!%Y4%B!|R~!|R~!|R~!|Rp7!|R;!|O+!{zSP!{z>7!{z0Q!{m?Qf0Q39Q36!y$2!{m~!{m6IQ7wQ6;Q3NQ7H!#;u~!#;uwhQ!#I;0!#;HKR!#HQ0Lf0O2S8Sf1O2!#;H9Tf0Q3P!#Yr'p+01_!}t~!}t~!}t8!}qt!#:4B!$\X&3OO2O!$Q]4!#HIE!#G7$G!se,!xjJU!}s0Kf!tR&2!#:]%G!#Mw8Vf0Q3N!xn~!xn>!}b&MQ7v!s/$JQ7Lf\!#7z~!#7z+!s%2!vW$!s%44SQ44Q4T!$\F0|O2!s7'!$\`1oO2Q!$\U$S8WO3S8XQ!$\X0S8Y!#W|+Z!s`$!s+/\f7!s1'!$E@$f4!#XK%7O2S8ZO4O4!sI,]f7!sN'O4O4S8[f1!se27!s6;!s{$6O2S8\f5!sl/!sp%]!#I_z!$[?&2K!{F+S8^!#Pa:9O6S8_O7S8`!$[0C!#<'E!$\a$yO2S8aQ4gO3g03ARS8b!sA'UO2S8!$\L&!t@`!ub%8a!srK!#3w9!v59:O6S8d!s[R;O6S8e!s[R<O6S8f!v{Bc!$LV3V!{R%!#O9&!s$%!$`:z?!x+'^!yi-h!uH;=O6S8iO7S8j!t_~!t_$2T!t_-k!t_;>O6O7S8l!t\w!#aq%!v=%9!t\-m!t\;?!t\%n!#:PU!~0/o!$cc$S8p!s,%q!$cq>!#:e,7!s+$8i2Q4__x4!s4$Qi2R4__x5!s4$Ri2S4__x!sV%Si2T4__x!s^%T!#FO-i2U4__p!t+%Ui2V4__p!sx%Vi2W4__p!sx%Wi2X4__p!sx%Xi2Y4__p!sx%YS8r!#8~M!#BU'6O2S8s!#7\$tQ1!%8N%f6f1O2f5O3Q1cQ1Jf;Q1Jf<Q1Jf=Q1Y!$#z$!sk$Qf?O2S8u!s3&AO2S8v!t,&8=f7O2fCO2S8w!'LW$7K!#kY0!s+5S8x!s;2!$f51!s+$Q!s+$R!s+$S!s+$T!#IS-!s+$U!s+$V!s+$W!s+$X!s+$YS8y!#f'$3:Q3@Q3CQ3BQ3A!#t0'3!%`j&S8z!s8-27!sB+!%4[%!#yC+!#y&'!&'n+p!sT&fMfifqp!&&J&cp!&#A&eO!#?n$!#@L~!#@L-PQ7u!s/$NQ7O!#Sw~!#Sw0J!#zU'p+01a!#Sw~!#Sw~!#Sw8!|xF!#B{:}O2Q8XO3Q!$x18!#BT6!#AH,5O2S8{f2!#AH+f8!#Bp98O2O4!sF/]f8!#B#-f!t:8!sk&8Q8\!sb%!t65!sO3Z!sO1O4O4!#L-Z^Q8d!#<wy!#;8$mO2S8|!#Cm,3O2S8}!#A<'!#:K?}!#:K,:O2S8~!#MW5!#Bj\|!#:<&90!#BmZe!#ZY`8~!#ZQ3f!uTG!#@9D!#>}D!#=i,8K!#=4$!s$'!#=-L!#<~$!#<v$!#<n$!#<f$i2Z4__x!sF%Z!#<t-!#<l$!#<d$!#<\$!#<T$S91!~IN1JQ1cf8!#;c%Kf6f7O2Q1Kf7f5!#;z$c!#<8&!#]J%3f!#]I'=!#]I$uQ8vQ!#;w'@!#;wB!#;t]Z!#;zFS92!#;t/IQ3FQ!#;_/40!#;_'w!s0+I!#;iE!#8f%fMfUfap!&?l&!#;h~!#;h@SQ7t!s/$QQ7RfT!#U6~!#U6Q!#T<3!#SI-!s+-8{f7!#7X$!#Sx,!#T+19!#\DC!#Q{hgQ8|O3Q!#Qk'2@O2S94!#PwI!#5R\d!#5lT!#PHB94Q4?Q!#P5:8pO8S95O8S96!#4Uh!#4GF!s+$YS97!y]O!#IY,1f6!#IY%!#H@~!#H@%98!#3J/HQ3G!#3M3!#3CQu!#H-+]!#3D~!#3DKVQ7s!s/$TQ7UfP!#3D~!#3D\!~[~!~[/8|Q4g!~[%!~P5!|4~!|4<9Q!#O[1!zA9u!zAPw!zA/e!zA~!zAKZQ7r!s/$WQ7Y!#OI~!#OI$RQ8Tf0!$I2'3!&4Y13!&4Y%!sD,fL!#qh~!#qh~!#qh~!#qh&i!#q6WX!#q6R9:!#q6/Nf0!&iQ'Nf1!sw$!#8X3NS9;!%t~+!x='!xI0K!#qC~!#qC5]Q7q!s/$[Q7\!{R~!{R1!#35-fM!#yv~!#yv~!#yv~!#yvJ!%OJ-9<!#8m-<!{/K=!{/5!%I?$4j!{$7>!{$+!#4M,!x=~!x=<!{$&`Q7p!s/$^Q7_!#>m~!#>m5!#>d5!#]='8W!#x[29?!#x[@6!#\i38\!#K2$@!sB,!sH03Q8{O4f6!#\w2!s4'!#\#]!#mF88O6O7S9A!#\B}8O2S9B!$Qz/Q8_!#[Zg9BO!#wF`h!#_7^8kQ8e!sd]mQ8f!sd/h!#Zro!#D/;S9C!#GDE!#oo&5O2f6O2S9!$fK$Kf5f1O2f8O2Q8s!$H7+!sI$E!+;F&9E!+23'KQ8=!sD%Ff?!s[$!#ZOo!#M};S9G!#FV-!%uw&!#FC/O2!#N$:!#F\=!sm+!#Z=+!#FW-!#5c$!#l5~!#l5~!#l5=!yA<!#5[9!#59-]!#5#4!#ZA6!sK-!s2;!#5XD!#4y[8_!#=3DH!#Nu+!#=0-5!}h~!#Nq1i2[4__p!sj%[S9H!wpODQ1Jf8Q1Kf1!#eN&Jf:!#zg-Nf6!'6u%!#zi&9Ef>!s0+@!s0&FfB!#G>$6!#zYE!~1k!s+$!#Y0%!s+$[S9I!#Qs71K!~&-!}g+!~M4!#R&E!~L0!#R$7!}w%!#AR~!#AR-cQ7o!s/$aQ7b!#zK~!#zK0E!$r9'p+01b!#zK~!#zK~!#zKW!#56I8{!#C2R!#4X_!#tu^!#Bv%JO2S9J!#u$2!#CoW!$o<$yO2Q4HQ9J!#Cl'd!$8H_8h!#B>_k!#B>1!#B|S!#Vw-!#vr-!#88~!#vZ$K!#7vP!#v3&1f5!#v3%!#BZ%2yf5O2f9!$3`,N!#C\%S9L!#C5'L!#C505O2f!%_C$f5!#vhH!#8$gS9M!#7t/DQ3A!#7X1!$3#E!#4W&fMp!$2z6!#B~~!#B~,!#7U%fQ7n!s/$dQ7ef`!#ir~!#ir\!$IcD!#uOka!#ir$!$H14!$>_R!|g:!#irONQ!#q51!$:O&!z21p!z<P7!#>n+ifmp!$:=~!$:=HiQ7m!s/$gQ7h!#>p~!#>p/1Np+038!%rE$+038p+030!#aN~!#aN~!#aN~!#aNL!#|V,!|F,o!#aKJO!#aK4X!#iT,K!#iT8P!#o-%L!x3$!x:~!x:<!{,&lQ3U!s/$jQ7k!#qy~!#qy1p+035!&9[$+035!%54$!{,~!{,~!{,4Q9:Q!#n~+!uV$!u]~!u]<O4!%YVCQ1!%=:+g03B9S9Q!%YT%f!%YTkhO!%YT?!sE-w!s62|!s61!%<4$!s6,!%AA+!%YT=!sE+p+02g!s1,d!%YTTip+02jO2S9R!%YT$9SQ5nO2S9T!~N$Q9TQ7@!#D@'!%B:&9QQ9SQ5oO2S9U!sO&U!sO>pO2S9V!sO&V!sO>qO2S9!&+k%9W!$iQ$!sO8rO2S9X!sO&X!$VP$!sO8sO2S9Y!sO&Y!tI>tO2S9Z!sO&Z!sx>uO2S9[!sO&[!sO>vO2S9\!sO&\!#y^$!sO8wO2S9!&1,%9]!&PS-!sO2xO2S9^!sO&^!tI>yO2S9_!sO&_!ul>zO2S9`!sO&`!sx>{O2S9a!sO&a!sO>|O2S9b!sO&b!ul'!%XqBS9ceQ9ceg03C>S9dQ9SQ4SQ75g03DHS9eQ10O2S9fQ78Q!s4$Q5nQ7@O4S9!{i$!s@0o!s@&h!s@4p!s@&i!s@4qQ7GO4S9j!s@4rQ7KO4S9k!s@4s!st&l!s@4t!sZ&m!s@4u!s@&n!s@4vQ7XO4S9o!s@4wQ1dO4S9p!s@4x!st&q!s@4y!tj&r!s@4z!sZ&s!s@4{!s@&t!s@4|!tj&uQ43Q9fO1S9v!#3m@S9!{=$xeQ9xQ6;Q1!&Y6,!#4'$kp+02lQ3ff0O4S9y!yJ&yQ1OQ1gO1S9z!y1%{i2\1xpB112!%o2$!sq<!&@r$!sv%|!sv&|Q1OQ7<O1S9}!sv%~!sq%S:0!stAg!so$:!&@l%:!%UG$>O1S:!zr%:3!so'4!%OV$:5O2!%I\$DgS:6!'U2$Q3tp!%MA&f0O2Q9{epB012\Q6;Q:0Q:!%a0%F<S:7!sZ'j!tR$!sZ,~!sZ/4Q3!&QM$3GQS:8!sZ'p!sZ1:3!sZ'!#;{&!ue2g03HfS:9!#;f%h!#;fkj!#;f@j!#;f1j!#;f1j!#;f1j!#;f1j!#;f@j!#;f-i!s1,f!#;fT!xx%O2S::!#;f$:;!zn%3S:<!y,&<Q!zf%!z^9:9Q:;!zW-3S:=!s_&=Q!zO%!s_@g!sZ%>!sZ&>Q!z:%!sZ&!#6U&S:?eQ:?eg03IlS:@!x@&g!x@li!x@Ai!x@2i!x@2i!x@2i!x@2i!x@Ai!x@/h!s1,e!x@U!|f$kO2S:A!x@$Q!#5@13fQ9z!s=6!&MT%9}!sB6gQ:2O4Q!#5h&S:BO2S:CeQ:CQ1`g03K6S:D!&,7%gQ:;Q43!#:y$L@S:EQ1DO2S:FO1S:GO4S:HeQ:Hg03MGS:Ip,2fxQ2=g03NTS:JQ3~!uw$DQ4D!uu$DO1O3S:K!s3$@Q76O1O1S:LQ79Q9wQ:Gp!{m,!xr`k!xrAk!xr2k!xr2k!xr2k!xr2k!xrAk!xr/j!s1,g!xrIS:MQ5N!xs&lp+02mO2S:NQ5PQ2B!&A{%hQ2Dg03ObS:OQ5~Q2EO1S:PQ4SQ76Q5V!xr%!s4%6}!s/'q!sF-nO1S:Q!s7-oO1S:R!s7-{O1S:S!s7-|O1S:T!s7-}O1S:U!t+'r!s@,5WO1S:V!s@'s!s/'t!s/'0!sR-[!tx+5VQ5\!s40]!s40^!s40_!uX,{!s/'|!s/'z!sO-c!sO,v!s/'~!s/&7!tX'6y!s8'2!s/'!t;/j!sj,x!s=-l!s=,w!|:$6!%q1FO!xU$W!sC=Q43g03PlS:X!'kY$5!wB$YQ!~/%!#Dw'!#Df'!#DU'!#DD'!#D3'!#Cz'!#Ci'!#CX'!#CG'!#C6'!#B}'!#Bl'!#B['!#BJ'9uQ!#3^2fQ7X!#49<!sB8g!s=9n!s=9o!s=9{!s=9|!s=9}!s=9~!s=85W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9!yC95!y#95h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!#JVB!s$ES:Z!sGAQ43Q:EO1!#<U$Q:EQ:EO2O1S:[!sA2!s%&6!#Pl$:\Q9eO2S:]Q76O2S:^O1S:_O9S:`Q65Q4C!#=L$R3S:aQ45!&G{$2S:bQ78Q!s9,Q!sU$O4S:cO2Q1CQ:bg03S=S:dQ2=Q!#=Z%DQ:KQ:Lg03T?S:eQ2B!#=H$g03ULS:fQ10Q:MO2Q:GO5Q!&I9&8Q:cO3dQ4EQ4CQ1>Q1bQ2BO1S:gO2S:hf4f3f2f1f0OL!&V8-g03UlS:i!#DH%j!#DHkl!s6,!#>T6!sE-w!s62|!s61!#>T$!s6,!#>T$!sF-!#>T6!sE+p+02k!s1,h!#DHTmp+02nO2S:j!#Ib%kg03W2S:lQ:`O1S:mf0!&2&%7Q16O1S:nQ1!'$K$3X7S:of0g03Y?S:pg03ZHQ79g03[QO2S:qQ:mO2O2Q1EO3S:r!&2n%1[f!%an$:s!&B;%lf1O2O!'w\%i2]1rpB112]!x2%\US:t!#Dx%iQ:kQ:`O4!&[\4j!#@_%!+a_3!&4'$!uP$]ZS:u!uP&vO2O1g03^]S:wQ:k!sb$g03_eS:x!sJ&yO3!&\;%!#K:$i2^1!#vP$^!'0P1!y|+k!y|lm!y|Am!y|2m!y|2m!y|2m!y|2m!y|Am!y|/l!s1,i!y|Unp+02oO2S:z!y|&{Q!yo,:nQ!y1+!y$+m!y$%S:|!#q-,]!sU$!xy'jQ:{!xy:k!xy&j!x'$S:}!x|5{Q!xo%Q:wQ:{!sv&!x]3!xX%!&bk@l!t:&k!t:&~!&bn3k!&bn4!v0$m!&bn4!ya1m!yalo!yaAo!ya2o!ya2o!ya2o!ya2o!yaAo!ya/n!s1,k!yaT30p+031O2!y^%;0!y^Co!#3`-!y[6lQ;0!y[:m!xG&l!xG%;1!y[4;0!y[-;!|7&!y[4!xA0n!xAk30!xA@!sE/w!s62|!s61!$'S$0!xA1!sF/!xA6!sE,!w'$!s1,l!xAU!tM$2O2S;!xD'3Q:mf1!xD51[f3f1O2S;4!xM%3!&-5$;5!xP>mQ;3!xP:n!xP&!+nc$S;6!xP+1!xP'3!xP/3!sS%!xP2!~}@30!t2&o!&nj8o!~z432!v3$!~z4!yY'30!yYl2!yYA2!yY22!yY22!yY22!yY22!yYA2!yY-3!yd-n!yYU3p+034!~t&Q:mf3!yS86!yD%7!yS&3!~zA30!w7&1!w7l3!w7A3!w723!w723!w723!w723!w7A3!w7/2!w7,o!w7U4p!$%E$S;!&g>%;9!|r931!{f%30!|r&:!{i+4!|r'9!|r/9!sS%!|r3!x;57!x;%;!x;&4!s5%<!x>>1!x>&2!x>l4!x>A4!x>24!x>24!x>24!x>24!x>A4!x>/3!s1,0!x>U5p+036O2S;=!x>&>!x>:2!x>&1!x>&?!x>+5!x>'>!x>/>!sS%!x>0!#60@4!t0&3!#607!s=&!#60/6!u9$!#604!yG19!y8%@!yG&6!~\B4!yD&5!yDl7!yDA7!yD27!yD27!yD27!yD27!yDA7!yD/6!yO0!yDS8p+039!#Bc'A!yA:!+B3%3!+At$S;B!x:+8!yA'A!yA/A!sS%!yA1!wY/5!wY&6!wYl8!wYA8!wY28!wY28!wY28!wY28!wYA8!wY/7!s1,4!wYU9p+03:O2S;C!w\&D!w\:6!w\&5!w\&E!w\+9!w\'D!w\/D!sS%!w\-!}uA8!t-&7!}u97!}u5:!u7$!}u5!xe'7!xe&8!xel:!xeA:!xe2:!xe2:!xe2:!xe2:!xeA:!xe/9!s1,6!xeU;p+03<!#A/'!x_8!+Az%3!+Ac$S;F!wZ+!&pW/39!v}l;!v}A;!v}2;!v}2;!v}2;!v}2;!v}A;!v}/:!s1,7!v}U<p+03=O2S;G!|d&H!|%/H!vu%!|%0!wD3:!wD&9!wD&I!wD+=Q1b!#vl$;J!sH,O3S;Kf!&VE$\!su&!s[3!wy+:!wyl<!wyA<!wy2<!wy2<!wy2<!wy2<!wyA<!wy/;!s1,8!wyU=p+03>O2S;L!wy&MQ:P!wy+M!w0%43Q:XO1!w~>;!w~&:!w~&N!wI+>Q!wv%!s@%!#?$&ef0O1Q;Kg03`iS;OQ17!s8$17f1O!&7T$CQ17f2O1f1!#WY$!'4z%aGS;Pf3f2O2Q!s/$!#^8$;Q!t#%!%Lj%;P!#dc$!s/%0!-:}$!sx$3O1!sA$!tW&S;RQ;Q!sB&4O1!t$$!sB&g03b1!#jH%3f0n20010!s#$12!s-%0i2_2b!#7,$_i2`2b!&V>$`i2a1n!s1$aS;SQ!uW4;!$bi$_!s+$`!s+$aS;Tf0Q1=Q1\Q1=Q2E!'%q$;UQ;JQ4!uM$2EO!,'5&;PQ1=Q;U!uZ$!s1$JO2O3!&:9&=S;V!#CS&!su,Q1a!s2%O2dO3Q;JO3S;WQ5EQ1>Q;JQ1>!xI5!+Fi%3!+FR$S;X!xI+@f0!s?,O3i2b1b!uj$bf1Q;Uf0O6!su5<!su&;!su&Y!su+?Q;U!s@,O3g03bUS;Z!#<+=>!ss&=!ss&[!#</3=!#</4@p+03?!#</-f@Q6;!#3D&!uV-!sj&!+ID43?!tL$f@O4S;\Q;SQ!x&2B!x&&]Q:g!x&'B!x&3]!x&+:g!x&2^!x&1B!x&-B!x&%:gO3S;_g03boS;`!x/$]!x/8?!wm%>!#?H0B!}N&>!}N+012bQ;VQ;WQ!sv&U!sv8@Q;]!s~$!w;&a!sz+C!t8%?!sy2^Q;_!yz&:g!sy8A!s_%!+DX1D!y#&@!sv0f3Q;]!yr-!tN/!sW&!tO'f0i2c3Hms!vu$c!v{%Q;Jf0!'`5%=Q:g!s3-!&vK%!#Lq&@!'<2$;bQ2PO3S;c!sD3QO2S;d!'<2$;e!sD3VO2S;f!'</$;g!sD3ZO2S;h!'<+$;i!sD3_O2S;j!'<%$;k!sD3dO2S;l!';~$;m!sD3jO2S;n!';{$;o!sD3oO2S;pQ!,Gt'S;q!sI3sO2S;r!';3$;s!sD3vO2S;tQ2xO3S;u!sA0zO2S;vQ2{O3S;wO2S;xO2S;yO2S;!sB${O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2!t921oO2S<3Q!'<C&3?O1!u%$<4!sP3rO2S<5Q!'<@6!s\$2!s^%6!s^3vO2S<7Q!'<=&!t0,8!sP3{O2S<9Q!'<:&!sP,:!v?3!uG$;Q!'<7&!sP,<!sP35O2S<=Q!'<46!u+/>!s[0:O2S<?!';P$3>!sH%@O2S<AO2S<BO2S<CO2S<DO2S<E!&r@$;cQ<1!}9&!#T~$=!,s5$1!t&&f0!{J$!|p%S<Fp+02RQ;bf8Q2GQ4CQ1DQ:o!s2$SQ:nQ6]Q43Q:n!tM%G!$DQ%<HO6!t=$eQ<0!t=3Q!t=2S!t=,Ip+02NQ;df8Q2Q!t=-QQ!t&,J!t&&gQ;~!t&3V!t&2X!t&,!+@T$Q;ff8Q2V!t&-V!t&-L!t&&iQ;}!t&3Z!t&2\!t&,Mp+02FQ;hf8Q2Z!t&-Z!t&-N!t&&kQ;|!t&3_!t&2c!t&,Op+02BQ;jf8Q2_!t&-_!t&-P!t&&mQ;{!t&3d!t&2h!t&,Qp+02>Q;lf8Q2d!t&-d!t&-R!t&&oQ;z!t&3j!t&2l!t&,Sp+02:Q;nf8Q2j!t&-j!t&-T!t&&qQ;y!t&3o!t&1!#4W'!t/'Up+026Q;pf8Q2o!t/-o!t/-V!t/&sQ;x!t/3s!u32u!t&,Wp+022Q;rf8Q2s!t&-s!t&-X!t&&uQ;w!t&3v!t&2x!t&,Yp+01nQ;tf8Q2v!t&-v!t&-ZO6!sy3z!sy2{!sy,[p+01mQ;vf8Q2z!sy-z!sy-\O6!$i<76;Q<4Q<E!t>21!wF5!#6{$@O1O1S<]!tM'p+02kQ<3f8Q1!wM-1!wM/^!vI%<6Q<D!t63r!t65!#7a3!-Q$%S<_!tD/gQ<5f8Q1r!tD-r!tD-`!tD&8Q<C!tD3v!tD5w!uT-a!t6/cQ<7f8Q1!ws-1!ws/b!t6&:Q<B!t63{!t65|!t6-c!t6/_Q<9f8Q1{!t6-{!t6-d!t6&<Q<A!y430!|<51!t6-e!t6/[Q<;f8Q20!y@-0!t6-f!t6&>Q<@!t635!wt7!#:Q1!wt+g!tD/WQ<=f8Q25!tD-5!tD-h!{Y5:!t;3p!#;W%!s}-VQ<?f8Q2:!s}-:!s}-i!{]3Q;\eO4!#H1%!#D:%i2d4__r!s4%d!t'$ci2e4Hinv!s4$ef1f0O2n211100001012!#Oj%!sF$=i2f3Hfr!s3$f!sSEg3H!-[|%g!sSC!s+$0!sL'0!sL-12\000i2h1e!u/$hi2i4Hsok!s4$ii2j3Hfb!s3$ji2k3Hv!s3%ki2l5Hpin!#G6$li2m4Hsc!&~T$mi2n3Hs!v%%ni2o3F0'!s3$oi2p2F!td%pf0O1Q3qQ5DO1Q;`!$:8$cKS<jQ5F!+9^$<kQ1D!x'$!sB$hS<lg03dFS<m!sd$<mQ<jQ1f!'~f%gO1!%<\$1LO2!%h>$E!|+11Eg03dd!sy%Q<k!sG$Q3q!s7$!'mB,gO!'mB%<n!,V{$!-oE&!sQ+!tq%3O1!sr'jQ!sR%!tC'!#UM%e?!uD'f0O4!'mZ%DQ<lQ<mQ1E!u;5f!u;&S<o!u>1!v%$J!sf'!uw%!s>%CQ1Df1Q4D!tF'S<p!s<&0!s<$!s[,1!s[&S<q!uH&<!uH%Df2!sg-g03e`f0O1f1!#WR6!vq%!sy$ppB112bf0!u;0h!wP/S<rf!u;$!tS%r!ta&!%'=%!v^+!z^%!t~,0!#YS/<s!s;&!#Zb+!s[$!#Z:$4DO3S<t!uI'!&$F%!#Yx1fB!t1%!uJ9i2q1m!uO$q!s+$a!tp&<s!uX$q!#YP$f0!u[,j!u[,!tw%!~f%r3Hon!s3$r!s9%!s2%!yN&!xD%3Q5E!s4$nQ1!yk$5GO!~'%Mf1!'t+%a!z@&up+02XO6!z:,<u!z:'5I!'j/~!'j/~!'j/b!t3%!z'+!#c5G!#c7&!'j2&<vO3S<wQ5SQ1EQ5TQ!'of/<xQ4SQ5Jg03fbQ6rQ32!$Wu'5VQ:YO1S<yO4S<z!sO%Q5SQ4DQ5TQ5UQ<yQ5~Q2yO1O2S<{!s~/|!$M6'3S<}O3S<~f!#3`,62Q<v!'pn'<v!'pn+S=0O3O1!'ps,cQ<vQ<xO4e!xy&<wQ<zQ<}g03gk!sK+!+5h3h!s0/f!#;|$!vm/1!'|Q'!s9$i!$l|$!z_%!'B}/f!tf%1!'B}2g!#4e$!'Bz3hO!'Bz4=2!'Bz5i!'Bz5=3!'Bz;i!s~2!sU$4!%2|%!'Bw'kO!'Bw%=5!sj'!s>'!'Bw7!'CO&!u#36!%3qk1!%;u@!%;DA8b!%mR,!%;5?!x@+f0!x8%1126f!xN&39O1O!s[%!%7c~!%7c$3!zB0RQ1Sg03i6S=7Q1Pg03iSS=8!zm'O1S=9O2S=:O2S=;O2g03j3!sg-=;g03j!'OR$!x?%!sA'O2S=<!z@$!sS-O2S=!%O:%!sC3!yd%!tT$!+U]+S=>O2S=?O2S=@!tL$kAQ=<Q==!s+$@g03kj!s1$<Q4Cp-0Q=<O2O3g03lPQ!#;%%N!w=$!wN$\!s4%!#n>$m5!+DX$0O2O1i2s1y!sJ$s!sP'!}`5Q4C!}^0O2Q=;Q=?g03mSS=A!t@'!s%/R!tL0!s19!+P%&!t,$g03n9S=B!tv+n\S=CQ1R!ty&!#ib&!#;m'SQ1S!th'SO2Q=:Q=>Q!t\8=7!t\E!sJ$!t\+Q!tW'Q=CQ=7!tR;PQ1P!tR'PO2Q=9!x3'g03o@!$`e%!so&8Q=8!tK:9e!tE'8f0O1!t5&\!#6=+!'`%%!t9&!y>'O<OBOBO<O6Q=1Q=2Q=3Q!#4,'=5Q!#38JK!zB$>!+EM-=>!#6G'=?!#470!#65/=>!+E0?!sb0!sC$!#4Ld!%{YPh!&3lL1P!&jR+=D!%]C-!t&`!&qA'A!+>l'!&4uD!t^$JQ8S!%J<%PO2S=E!#3J$!+OR%!+Jj&P!#P@$!w,-!#6a+;O1p!$R`$!t'$!#6f~B212Oi2t!'N%%!uJ%ti2u!s7&!tP%uO4O3O6O8Q2;Q45Q1BO1S=FQ=!+%t'@Q=F!|N%e!#?0%d!#T\%!'wj~!'wj~!'wjV!#E?,iO!#E?R!'wm%=GQ6rO2Q32O2!,dN+O4g040fQ=F!$#=,0g041Hf0O1Q62Q=GQ<yO2O3O2i2v2b!#8j$vO2!#D23z!#D20!#E:'f1!#E,/<{O2Q=0!+6h/!sg%|O4eQ!+6c$<wO2O6O6O6!+2I-<vQ!#Fe$<xQ<~O3O4S=HeQ=HQ!+6U1dQ=GO3!sS'|!s/'z!se,!#F~'O3O3S=I!+3\0dQ=GQ=IO4S=JeQ=JQ!+3W1f!#vK$=K!+3W7f!#vK$=L!#vK$=M!sG6VO2S=N!#vN$=O!sG6ZO2S=P!#vQ$=Q!sG6_O2S=R!#vT$=S!sG6dO2S=T!#vW$=U!sG6jO2S=V!#vZ$=W!sG6oO2S=XQ6KO3S=Y!sG6sO2S=Z!#v[$=[!sG51!sh$\!#eN'2!'oH$3S=]!sS6rO2S=^!#dk7!#I+%!sa$_!sa6vO2S=`!#d0'!t6,a!sS6{O2S=b!#cM'!sS,c!uY60O2S=d!#bj'!sS,e!sS65O2S=f!#b/7!u8/g!sa6:O2S=h!+22%g!sN%i!sN56]O2S=j!sN&d!sN%k!%AE$=lO2S=mO2S=nO2S=!wC$pO2S=qO2S=!v}$!wx$tO2S=uO2S=!vV$wO2S=xO2S=yO2S=z!+2Z$;Q6;Q=MQ=zp+027!s4$OQ=yp+023!s4$QQ=xp+01o!s4$SQ=wp+01k!s4$UQ=vp+01g!s4$WQ=up+01c!s4$YQ=tp+01_!s4$[Q=sp+01[!s4$]Q=rp+02T!s4$_Q=qp+02P!s4$aQ=!y[$L!s4$cQ=op+02H!s4$eQ=np+02D!s4$gQ=mp+02@!s4$iQ=lp!+2h&!vK$p+02]!+2ZQ=KQ!$<-,!%X+~!%X+~!%X+N!#9n,j!#9nR!%X/&={Q!+2U4=L!vi&={Q!+2M4=N!sD-!+2E3=P!sD-!+2=3=R!sD-!+2$3=T!sD-!+1x3=V!sD-!+1p3=X!sD-!+1h3=Z!sD-!+1`3!#5X$!sD&!+1X3=^!sD-!+1C3!#5+$!sD&!+1;3!#4u$!sD&!+133!#4f$!sD%!+1'4!#4W$!sD&1!sD4h!sD-2!sD4j!sD,!+0fP=|eQ=|eQ74Q={!|W%79O3S=}eQ=}Q6;Q!+#f$!+#J$!+#-$!'~b7!'v}$=~Q1N!s8,Q7KO2S>0O2S>1!sa$!'~,6!sa%>!#LC$u!sa13O2S>!%c]/!}-&!s[&5!s[$w!s[16O2S>7!s[1|!s[-8Q!&[y&!s[%XO2S>9O2S>!$0?$JQ!'y=$!#\8'!'0\$>;O2S><!s~0!~3%!s~&=Q!'}f'!t[,>O2S>?!s{$!'}96!sa&@Q!'}9'!sa,AO2S>B!s[/p+02hO2S>C!'|f%h!sQ&DO2S>E!sQ3eO2S>F!sQ&e!u_&GO2S>H!v<1Mp!#^3&S>I!#XU+kO!+fZ%>JO2S>K!#:w$>LO2S>MO2S>NO2S>OO2S>!sL$QO2S>RO2S>SO2S>TO2S>!sX$VO2S>WO2S>!tQ$Y!'}s:!v+&Z!#at2jO!#at+!'|^/000S>[!#ae5l!#ae5>\!#ae;lO!#ae4>]!#ae2nO!#ae%>^!#ae/nO!#ae7!$vZ$!#ae4>_!%q7l<Q!'wa6fO!%q1~!%q1->ZQ>[Q>\Q!vL+>^Q!uWoCQ!'s0&!'rw1f!'rw~!'rw7>YQ!'rw'!un~!un%!&>Q&!'pC0d!xG~!xG~!xG7LQ!'l89!'cI~!'cI6FQ>XQ!'l8'!xG~!xG1!'l80e!xG~!xG~!xG7PQ!'hj9!'}a~!'}a6IQ>WQ!'hj'!un~!un%!&%B%!'fc1`!xG~!xG~!xG7UQ!'cL6!uW~!uW1!xD%>1Q>VQ6;Q=~Q>0f]!um~!um&rQ!'N/B:!#DQ'`!s8-!$m:+!'N/L:O1fNfjfrp!&:k0!#;7$!&:p~!&:p4PQ>!&2i$NQ7O!#5n~!#5n0!'N/0b!|M~!|M~!|M691Q!'?q6!yI0!$s|+!$t^+!'?qONfVfbp!&AD&!yR~!yRA>4Q>T!s/$2Q>3fU!v{~!v{&7Q!'7J9!v~0!vtRu!}I,^!vu~!vuM7Q>S!s/$5Q>6fQ!vu~!vu&!'3~;!vu1u!vuPw!vu/f!vu~!vuK:Q>R!s/$8Q>9!#>g~!#>g/!#W'&!vW%!'3~,:!#QC$!sD,!''p~!''p1!yh~!yh%!&AA-!uX,!ud0L!#?8~!#?85<Q>QQ6;Q7{Q>;!xm~!xm1!|P/fN!xO~!xO~!xO7=Q!'-h3!xO%!ud~!ud;!xO&?Q>P!s/$=Q>>!ux~!ux&CQ!&{[9!#5x-O2!#:9:!#69=!sm+!#>#+!#64-!vV%!yZ~!yZ~!yZ0HQ!&sxB!#Ad/!vj4!&sxK!vi&!#9z7!v<%!#H<~!#H<-cQ>OQ!&sx'!#H<~!#H</!&sx0c!#45~!#45~!#454KQ!&i]6!y=1!&i]NNp!#NP6!}$~!}$/!#4v%BQ>N!s/$@Q>Afa!vc~!vc&!&f9;!vf1p!vpP7!}/,jfnp!#RG~!#RGG>EQ>M!s/$CQ>D!}1~!}11!&^2$9!&f9'9p+031!}7~!}7~!}77OQ!&c\09!u]~!u]<!xP&HQ>L!s/$FQ>G!#IW~!#IW1p+036!&c\'6!#s2$!#IA~!#IA~!#IA?!uV$!u]~!u]<!xP&K!&i-%>IQ>J!#O%~!#O%3Mp!%F6%!,c&$!s5'p+032!xZ~!xZ~!xZ5!&q?u!$NE/=D!+XQI!&pj,!$MJ$Nf!w?%!$M:-!s+$N!#Ps+!wY'!we~!weA!&k@E!&kB0Q!&k='!&Q;~!&Q;~!&Q;M!$:7,kO!$:7Q!&Q>%S>a!&k@$>!&dj%>b!&f59>a!&k@$>c!sO&c!sO>pO2S>!-2\%>d!sO>qO2S>e!sO&e!&k@9>a!&k@$>f!sO&f!&g/9>a!&k@$>g!sO&g!tI>tO2S>h!sO&h!sx>uO2S>i!sO&i!sO>vO2S>j!sO&jQ!&k@8>a!&k@$>k!sO&k!&k@9>a!&k@$>l!sO&l!tI>yO2S>m!sO&m!ul>zO2S>n!sO&n!sx>{O2S>o!sO&o!sO>|O2S>!,y2%>p!ul=:YO2S>q!sO&q!$ZC%!$;tES>reQ>reQ9dQ>aQ!&Cg$!&ML~!&MLV:YQ1!|^$s!&EAES>!z;$ueQ>uQ!&hs7!&V%$!&hs&>v!vT&v!&a'%S>wpB!&hf<!sd'!&hf,>x!si&x!&a5%S>y!si%S>z!slA!&h^$>{!sg&{!&aB%S>|!sg'}!$:>%~O2!v&$!&hQ0!&gA+>w!&gu,>zQ>~!sU$!&hL0m!sU,y!sU/}!&hL$Q!&hG1!sU-|!&hGAQ!&hB'i!#8kk!&]4~!&]4_!#8k,m!#8kSN!#8k$?0!&hE&?!$>E%?1!&hEB?0!&hE/?2!s_&2!&hEB?0!&hE&?3!sZ&3!&hE9?4eQ?4eQ!&h@'!&mZ~!&mZ~!&mZM!x>-l!x>T!&m]$Q:BO2S?5eQ?5Q6;g042E!$`x%hQ?0Q78Q:EQ1Dg043N!%&F%1OQ2@O1S?6O3S?7Q1EO4S?8O4S?9!#JX%!x0%4oO!,:S$!-8K,?6O!-Ib$!$EB/!$Fm$?:!$EB2lO!%$88mO!%$84?;!$EQ5n!$EQ5?<!$EQ;n!$EQ5?=!#I|%!$EQ&!$Dy'S?>!sj'!s>'!$EQ72O!$EQ7??!#Jq~!#JqG!,38-!'n8D!+|}22O2!$qb+!#K:N8H!vV'sf!-4e$!#K;9!$BP1!$Gq~!$Gq0?:Q?;Q?<Q!xl+?>Q!wwp!wz]!,2MI!wt2?6!,%s$HQ!-Kv/!wzFB012!,%^,8M!~2%f!~'-!x'5!s+$P!$E&7!$JK~!$JK2!#9D'!$uo$?0Q6rO2S?@!z4&!#4M%?@!uB,O2eg044US?AQ?0Q?7O2eQ1Dp-0g045[!#5f$Q?8O3g0468!#6+,g047=!sF-S?BO4Q!sm&BO2n!%?~&20101eQ?9eQ1`O4Q!&w9'hQ?0Q4SQ:FQ?8Q:GO3S?CO4S?DeQ?DQ!&w&+Q!&v}-1EQ:KO3S?E!s7$!&vx$g047ZQ<yO1Q:LO3S?FQ79Q>tQ?Cp!#>X+!#;__!&_W~!&_W_!#;_,nO!#;_KS?GQ5NQ:j!&w0/iQ2DQ:OQ!&v{K!&vs'!&vk'!&vc'!&v['!&vS4!&vK=<{Q!&sRAQ!&sM&:Y!tg%!#L|~!#L|P>sQ!&jCB!$z,$:EQ?7Q!&j3%O3Q!&j@-SQ:^Q78Q:]Q76!s/$\Q9eQ78!&jO$!#?~$O4!$}R+Q<yO4Q:_O3O9S?HQ=IQ4CQ!&j<3!s@$O4S?IO!&j<%Q!&j71?EQ?FQ!&j2'>tQ!&j,$?GO2Q?C!&j,/?I!&j,%!&ir<!&bo~!&bo~!&boW!}<-oO!#EuR!&br%?JQ:lQ?HO1S?K!&\B,1!%Zk%f0Q:pQ:qQ?!#W3%EO3S?LQ!&c$??JQ?H!&7;'!&bf5?JQ:u!tD&MO!&-d%?J!sd%:x!s@&N!&bv7!&hP:l!x_ln!x_An!x_2n!x_2n!x_2n!x_2n!x_An!x_/m!s1,j!x_/!#GI$!x_O!#V^$o!sb%!&FB%?OQ!xc0?L!$pr%!&b#'n!&b#AkQ?O!xZ0~!xZ5OQ!xR-O!s\&N!&hBJ!&b_/!&\+$l!&+63!uN$2n!&h$B!&be~!&be~!&beM!y9-2!y9S!&bh&?P!y,=!&bSA?P!x|/!&b9,!x|+P!x|/P!s\&N!&gc>o!w|l1!w|A1!w|21!w|21!w|21!w|21!w|A1!w|-30!w|,m!w|03O!~7W!&dm$3!~7+QQ?K!&gr,!x0+!&gi'1!~7BnQ?Q!x9/!&2C+2o!#C?%n!&2D0!&gc&?Q!xP/Q!ss&N!&gcB!&^a,!&8B&0!&7V43!ub$!&gL<!&c;~!&c;~!&c;M!yB-5!yBS!&c>%Q?K!&gR,!y3,7Q!&b$~!&b$~!&b$r!w'-6!w'T!&b'%?R!#5b/!&ai+!&g%&?R!|8/R!w%%!|83!wj3!&fx&5!&`WA!&MC&3!wsl5!wsA5!ws25!ws25!ws25!ws25!wsA5!ws/4!s1,1!ws07O!#6<W6!sb%!#6<&S!#5P833!&E}%2!#5P0!&g%&?S!x>/S!sP%!x>0!#5N6B!#5N3!/|f43!uy$6!&fj6!y0,!&fa&7!y0B!&b-~!&b-~!&b-U!y0-:!y0S!&b1&?T!}}0!&ao+!&fM&?T!xe/T!w%%!xe1!wE/6!wE&7!wEl9!wEA9!wE29!wE29!wE29!wE29!wEA9!wE/8!s1,5!wE0;O!}OX:!sb%!}O'U!}O:7!}O&6!}O1!&fY&?U!wh/U!sP%!wh-!}M7F!}M4!/|e4!&bg$:!&fB<8!xZ&!&bC~!&bC~!&bCM!xZ-=!xZS!&bF%!|v0!&a3+!&f-0!&a3~!&a3~!&a3M!vi->!viT!&a6%?V!{Y/Vp!zC$!{Y0!w,%!&`o+=!&`o1S?W!&eg2!sS/!wZ/;!wZl=!wZA=!wZ2=!wZ2=!wZ2=!wZ2=!wZA=!wZ/<!s1,9!wZ0?O!#4yW>!sb%!#4y&X!&ev,?X!w?%!&ev9!&_B,!&e\&!&_B&!#={$!&e\$?W!&[<%!&<t$!&a=-!&_7,!&`{%!&_6&!xO$!&`v3!&^{,!&`\&!&^{'!&`W??!#7/%!&];1!#6A&>!#6A4Ap+03@!&`T;!u/-!&a@C@O4S?Y!&]>%!&_1?@!&]w-!t0+!&_1&!&^62!&_1DA!&_1%!&]x$S?Z!sz+C!&^P-!sy,!&_1DB!s_%A!tq1!&_1&A!x,1!&_11!tN/!&_b1!/1<%!&_&G!&Zg-<3Q<]O3S?!%dY,<5Q<_O3S?!-le,<7Q<aO3S?!%dT,<9Q<cO3S?^!s:-;Q<eO3S?!%dA,<=Q<gO3S?`!s7'?!&Db-S?aO2S?bO2S?cO2S?dO2S?eO2S?f!&Xm:>!&Xm$!&XW$SQ;bQ!&X&<>!&X&$!&Wl$OQ;dQ!&WR<>!&WR$!&W<$KQ;fQ!&Vz<>!&Vz$!&Vd$GQ;hQ!&VJ<>!&VJ$!&V4$CQ;jQ!&Ur<>!&Ur$!&U\$?Q;lQ!&UB<>!&UB$!&U+$;Q;nQ!&Tj<>!&Tj$!&TO$7Q;pQ!&T5<>!&T5$!&Sw$3Q;rQ!&S]<>!&S]$!&SG$oQ;tQ!&S,3>!&S,$!&Ro$nQ;vQ!&RU>?[Q?f!sf2!&RU;!1xi%!|?%p+02l!{:$!&R8%?\Q?e!sq3!&R8F!1y;'!t#,h!|#$!&Qs%?]Q?d!t#3!&Qs:!tr4d!|^$!&QV%?^Q?c!sq3!&QV:!sq4`!}=$!&Q9%?_Q?b!w@3!&Q9:!sq4\!}t$!&Pt%?`Q?a!sq3!&PtF!vX6X!~a$h!y'5!&PW7@!sc1WQ<?Q!&P=5?Y!&P=3!s+$!&P5%!s+$e!&O'Gf!sLH!&Owc!tl$!/ak$i!s+$j!s+$!&O|$l!s+$m!s+$ni2w3F1!&OD$wi2x2W!sc%xi2y2F!&FQ$yf0O1i2z1sn200112z01021112h1112ai2{2s!s]%{i2|4Hfl!&G`$|i2}4C16!&Q&$}i2~3C1!#8l$~!'Zz@]!#gG%\!#>C7!s=&!#qu/_p+02^!#M^0ei307Rhold6!x'$30i315!s7$pB0131i325Rbits!s5$2!vo+0!w=9i335Routp!sU$3!sUE44!sU$B0134!wt7!sT153Rin!sS$5!sSE63Rpl!sS$6!sSE74Rl!#HX$37!sTE84Rpt!sT%8!sTE93Rnh!sS$9!sSE:4Rhv!t%%:!sTE;4Rnx!sT%;!sT?2!sT$<6Mmap_W!xX$<i3=!s6%P!s6$=i3>!s6%S!s6$>i3?!s6%Z!s6$?i3@!s6%f!s6$@i3A5Mout!~N$3Ai3B3Mf!{=$3Bi3C3Mzs!s3$Ci3D4M!xT$213Di3E4Minp!s4$Ei3F4Mwin!s4$Fi3G6Mcode!s`%Gi3H5Mwor!}M$3Hi3I5Mle!&Z1$3Ii3J3M!&Y{$3Ji3K4Mrod!s4$Ki3L3CS!|d$3Li3M5Csp47!s5$Mi3N3CP!u{%Ni3O3CI!s3%Oi3P3CI!v,%Pi3Q3CS!s@%Qi3R3CS!s@%Ri3S3CSI!s3$Si3T3CZ!sM%Ti3U3CZO!s3$Ui3V3CZ!sM%Vi3W3CZ!vx%Wi3X3Cf!sZ%Xi3Y3Cf!t%%Yi3Z3Cf!sZ%Zi3[3Cf!sZ%[i3\3Cf!wQ%\i3]3Co!sg%]i3^3Co!sg%^i3_3Co!sg%_i3`3Co!sg%`i3a3Co!sg%ai3b7Cnofas!w\%bi3c6Chook!vz%ci3d5CTOT!yR$3di3e6Cflush!s6$ei3f3CWB!s3$fi3g3CP!sP%gi3h3CI!s3%hi3i2C!tN%ii3j3CZ!tu%ji3k3Cs!xr%ki3l4Cre!tX%li3m2G4!{9$mi3n2G3!s2$n!#3RDo3G19!sS$o!#8mBi3p3G2!t4%p!|uEq3G2!t$%q!sSEr3G31!sS$r!tUEs3G2!sS%s!sSEt3G1!sS%t!tUEu3G1!~x%u!sSEv3G25!sS$v!sSEw2G2!sR$w!#3yDx3G!+l$$3xi3y3G!$Gv$3y!x<Ez3G!$HQ$3z!taE{3G2!tb%{!sSE|2G!vd%|!sRE}3G18!sS$}!sSE~2G!y<%~!sRD402HFpB0140!sR=i413HF!sy$41i423HFr!s3$2i433G1!uh$43i442HL!s2$4i452Hc!s2$5i463Hw!sX%6i472RI!s2$7i482HM!s2$!+p^$ri491!t]%9i4:1!sB%:!sB$^i4;4copy!s:$;!s:$]i4<1!t4%<!s7$zo").
Qed.

End ExtRet.

Section ExtCrcG.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRC : crc32_run6pj ROM.

  Lemma ex_crc_g : forall s c r copy R M F,
    hcrc_on s = true -> 0 < copy <= ir_have r -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    EXR v r copy R -> getr R 12 = zw F -> 0 <= F < 2 ^ 64 -> Z.land F 512 = Z.land (is_flags s) 512 ->
    exists R1 M1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1150))) M1 s6p_rom)
      /\ EXR v r copy R1 /\ LMEM v (mkW (cm_s1 s c r copy) c r) M1 /\ RETC v (mkW (cm_s1 s c r copy) c r) M1
      /\ MFRAME v (ir_put r) (ir_put r) M M1 /\ 0 <= is_check (cm_s1 s c r copy) < 2 ^ 64.
  Proof using C CRC ROMok.
    intros s c r copy R M F Hon Hc Hwr Hck HM HRC RI CI HL G12 HFr HF9. pose proof Hon as Hon0.
    destruct HL as (HF & G9 & G18 & G1 & G22 & G23 & G26 & G27). open_fix HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6p_wrap_h _ _ _ _ Msc) as C16. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (is6p_check_h _ _ _ _ Msc) as C32.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    unfold hcrc_on in Hon. apply andb_prop in Hon. destruct Hon as [F1 W1].
    apply Bool.negb_true_iff, Z.eqb_neq in F1. apply Bool.negb_true_iff, Z.eqb_neq in W1.
    assert (F1' : Z.land F 512 <> 0) by (rewrite HF9; exact F1).
    arm_symexP_open exr_pins (ilSx [AddrP.f_crc32] []) 16%nat [false; false] [RVal (EVar 47%nat); RVal (EVar 48%nat)] [(12, EVar 46%nat)]
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 64); (47%nat, 8); (48%nat, 2 ^ 64)] v r
      [copy; F; is_wrap s; is_check s] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXCG1 LEFT" G end.
    symex_reg HR1 (10%bv : reg) as A10. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (12%bv : reg) as A12. symex_reg HR1 (1%bv : reg) as A1.
    symex_reg HR1 (9%bv : reg) as A8.
    assert (A2 : getr R1 2 = zw (cv_sp v - 224)) by (rewrite (Hfr1 (2%bv : reg) eq_refl); exact G2).
    set (n := Z.to_nat copy).
    assert (Hn : Z.of_nat n = copy) by (subst n; apply Z2Nat.id; lia).
    set (d := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlen : length d = n) by (subst d; apply cbytes_length).
    pose proof (cells_rdn_bytes DPImg.psegs M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp
                  ltac:(clear - Rnx0; lia) ltac:(rewrite Hn; clear - Hc Rnx0 Rhv0 Rnh; lia) ltac:(clear - CI0; lia) ltac:(clear - CI0; lia)) as Hrdn.
    fold d in Hrdn. rewrite <- Hlen in Hrdn.
    destruct (CRC M R1 (is_check s) (cv_I0 v + ir_next r) d (cv_sp v - 224) (zw (addr! (AddrP.f_inflate + 0x1134))) Hrdn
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
    assert (P19 : getr R2 20 = zw 16209) by (rewrite (Hfr2 (20%bv : reg) eq_refl), (Hfr1 (20%bv : reg) eq_refl); exact G19).
    assert (P9 : getr R2 18 = zw (ir_have r)) by (rewrite (Hfr2 (18%bv : reg) eq_refl), (Hfr1 (18%bv : reg) eq_refl); exact G9).
    assert (P18 : getr R2 19 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl), (Hfr1 (19%bv : reg) eq_refl); exact G18).
    assert (P22 : getr R2 23 = zw (ir_hold r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl), (Hfr1 (23%bv : reg) eq_refl); exact G22).
    assert (P23 : getr R2 24 = zw (ir_bits r)) by (rewrite (Hfr2 (24%bv : reg) eq_refl), (Hfr1 (24%bv : reg) eq_refl); exact G23).
    assert (P26 : getr R2 27 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (27%bv : reg) eq_refl), (Hfr1 (27%bv : reg) eq_refl); exact G26).
    assert (P27 : getr R2 26 = zw copy) by (rewrite (Hfr2 (26%bv : reg) eq_refl), (Hfr1 (26%bv : reg) eq_refl); exact G27).
    assert (P8 : getr R2 9 = zw (ir_left r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A8).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl), (Hfr1 (3%bv : reg) eq_refl); exact G3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl), (Hfr1 (4%bv : reg) eq_refl); exact G4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv F104 F96 F88 F72 F56 F48 F40 F32 F24 F16 F8 Fd0 C16 C16b C32 Mret.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x113c .. + 0x1158: t4 := 30, t6 := 88(sp), ra := s0 (left), a1 := flush, a0 := ZP, check := the result *)
    arm_symexP_open [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 46%nat); (22, EAdd (EVar 33%nat) (ELit 168)); (25, ELit AddrP.a_inflate_1);
                (20, ELit 16209); (18, EVar 36%nat); (19, EAdd (EVar 37%nat) (EVar 38%nat)); (23, EVar 40%nat); (24, EVar 41%nat);
                (27, EAdd (EVar 43%nat) (EVar 44%nat)); (26, EVar 45%nat); (9, EVar 39%nat)]
      (ilSx [(addr! (AddrP.f_inflate + 0x1150))] []) 10%nat (@nil bool) [RVal (ELit 18446744073709535436); RVal (EVar 35%nat); RVal (EVar 34%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 32)] v r [copy; A] NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1134))) mem3 s6p_rom) R3 HR3 Hfr3 Hms3.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _ _, msteps _ _ _ /\ _ => idtac | |- ?G => idtac "EXCG2 LEFT" G end.
    set (M4 := wbytes mem3 (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) in *.
    assert (Es1 : cm_s1 s c r copy = iset_check s A) by (unfold cm_s1; rewrite Hon0; reflexivity).
    rewrite Es1.
    assert (HM4 : LMEM v (mkW (iset_check s A) c r) M4).
    { apply (LMEM_store_scalar v C s c r _ mem3 40 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_check_h mem3 (cv_S v) _ s A (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    exists R3, M4. split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrP.f_crc32) M s6p_rom)); [by_run Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1134))) mem3 s6p_rom)); [by_run Hms2|].
      subst M4. by_run Hms3. }
    split.
    { unfold EXR, LFIX, INF_FRAME; repeat match goal with |- _ /\ _ => split end;
        first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr3 n eq_refl); assumption end
              | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR3 n as G; rewrite G;
                  first [ reflexivity | change 18446744073709535436 with ((-16180) mod 2 ^ 64); rewrite zw_neg_mod; reflexivity ] end
              | match goal with |- ?GG => idtac "EXCG EXR LEFT" GG end ]. }
    split; [exact HM4|]. split; [subst M4; retc_tower C HRC3|].
    split; [subst M4; apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [exact HF3 | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]|].
    change (is_check (iset_check s A)) with A. lia.
  Qed.
End ExtCrcG.
End FXG.

