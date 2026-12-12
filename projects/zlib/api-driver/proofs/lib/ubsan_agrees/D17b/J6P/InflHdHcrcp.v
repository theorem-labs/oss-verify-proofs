(*         P2-E13: J6U/InflHdHcrc.v ported to the plain image by renames (                  ), then P's HCRC walks
   (                     + 0x1350 / + 0x13a8 / + 0x13c4 stores / crc32 at + 0x13f0, flags in a2, P's LFIX). *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): step 1 cleanup ::=
   idtac (local); each symbolic run with symex's five side conditions in separate sentences (text-local symex_open /
   ob_* / arm_symexP_open / arm_symex_open, the form of          's Ifw1         ;                  (a)); fb goals by
   ob_fbq (context-free closers first); Section lemmas pinned Proof using (their arity as built in      ). *)
(* E13 remainder (          ): HCRC with a gz_header (cv_hd v = H <> 0). The machine at + 0x1a44 loads head = H, checks
   8-alignment (UBSan, + 0x1a4c), stores head->hcrc = (flags >> 9) & 1 (+ 0x1a60) and head->done = 1 (+ 0x1a64), then
   goes on as E12's walk (InflGzHcrc2.hcrc_tail from the crc32 call). The BAD and leave paths store nothing. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzCom1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzHcrc3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdHcrcp () := KReplay.lz_vm "#%ZvI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vuY4D17b3J6P8InflHdSp5hbufs!wki8GzHeader9gz_h!s0$00C!u?15Logic3notI!s?72eq!ur/!wr4Z00C!un_9InflCtx6p5cv_hd!y,>Z01C!w%jrep6!ue9or00C56Stdlib6ZArith6BinInt1Z4landC!|Ls7is_wr!{x@Z02!tEvr_hol!uFu8is_checkI!y/i4LMEM00K!tvs2iw!yhb!su$GzHcrc1p4HCJE!yQ<6modulo!w3xflags!tH<3pow!tEg:!tE&Inv4RINV!~UnNI!ssoO!~883and!~9>2le!sB>t!tnj4LFIXC8!wSVPropExec4getrK!#:MC!#;b,!uz-4True01C9!tOU2E1:SymEx2Expr2zw!#4>xav!wM=3add!y>nP0!u9t6ir_put!v9xlef!t#ybits!vunI0!ttxnex!#@/:x00I!|aV6CatSim6msteps!#@U]2DP5DPImg5psegs!~=amkstC!~=@7Z_to_bv!wz]D6P6Segs6p7s6p_romC<!xn^;InflHdHcrcp3FXG5HcrcH8hcrc_mem!#<Pj2p5HCALL!yut:irset!{n\!t&Ghold!#5-<sub!}7nsp!#:Kjcv_S!tgnZP!ssj8cv_flush!#GX?3!t<eRod6p8A6P_JTAB!v%nR!#MKj6ic_ret!#3zV5Hoare6ret_ok!#3y@4BvWf!uukic!zam9IMG6P_TO!yqk9INF_FRAME!swj;INF_SCRATCH!v`n!|Zl4ic!~Cmic!#>=Y!ss:P!ssoW!}wo!ssqN!#5ojic!#5o$!svj7ic_TOT!wLk7cv!suo8ic_hook!#F<nfa!sso!#62j6cv_opq!#5:jic_nofas!#Gw8!#P3$!#:?no_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#VFY6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_Sbel!#kPX!sw66lm_ro!#d=eRod6p;rod6p_clear!toj5lm_scC;!ssZ2DP2Zi4IS6P;is6_scalarsK!#9hU3J6S8ISLayout7is_ptrs!#rWX!#[1?9iset_hea!#vPt3w_!#Fcj7lm_lens!#=RZMemRel5cellsK!$%I:3nat!$&X-!sE7!wGh6ZIface7arr_ge!#j>vs!vL%!wCmwork!tvx!t#[!tv68lm_code!#d>t8is!t$]!#5^9win!~'w_wind!#7Wk5lm_!tvv8ic_in!#szv3w_c!wkno!tqyr!xhvc_outbuf!xhnz!#WJkizs6p!thnf!#>/j8iframe!tkl7!yK%c!#:G`4cell!y:t6ir!{7[!#6l9map_f!uaa6mapped!tcrZ!svrS!svrP!svrW!yCt5ir_in!#xL;=pow_lt_mono_r!#Aj;4list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$EH=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$HQ:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!v^I3!|@<>pow_pos_nonneg!sN<:pow!sJ&!|eB2K!|eM2!u5D5Psatz06!sOK!tLO1!}k@3!sD@2!}kF8!{fE!#O><!$R$&2!skE7!tZF5!#71f!$Qy'8gzh_text!s|vime!s|p:gzh_x!$He$!s~o6gzh_o!#Eb`!$Rd'4optr!sqjhb_x!u`p9gzh_extra!s}p=!s}+_len!t%{max!vvmn!{Vuna!{Vr<!s|'!uqqc!tsp;gzh_comment!utucomm!ut[!wtAhcrc!s|udon!$N$=opp!x5i5obuf6!sr`5IS6hp;is6p_wrap_h!suf<!su$check!svh!tm%head!sub;InflGzCom1p:cell_lo1_4!szt2_8!#LA<mod_pos_bound!#D<59SatDivModCZ_mod!#C+%!#CWB6eq_dec!#FI16Specif7sum!#FI25Lists7ListDef6Forall02I!$$F\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!#k4;app!t0d6NoVal!#>x`<InflArmLib6p4famA!uoeF0'K!x<j5K!$]mc4e!#GG$!t`j1K!$uf?5Instr;branch_!sX&!u:j6!sok1!#PgA2!#^3`<cell_read_at!$tH78eq_ind_r!#Q,H1!#:s<mul!#4I<of_nat!sF<9mod_small!#5e5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#y[?0!$_3_3rdn!$ibeed!#S8C1!%%0:?!s<26BvBase=bytes_le_to_Z!#SuD3!#;ZB1!#:i`9scs!#:ji=!t`%_o!{i$!#]g73a!#5An3!u%d7pins_ok!#_J<prod00I!u$j!#`;=!t7$1!#YSE3!yKE4!{bfvv!v|d8vb_go!#?co:bmod_range!s{nh!s{ww!s{,!wTd3vf1!wUef!wU'!|Edrg!sp$!#H]`6region00K!smh!#5_a7fla!$d>$!#:5:snd!t1a6sok!t0@fst!#9EJ>Riscv!sE+8store_ok!xJd>symex_!sv'!$V#2Peano2le!%&/44Znat5Nat2Z6inj_le!$h%@;bv_unsigned!#>oA7!#B9%!#CK<to_na!#:ad8!{?&!|1e;!ve&ound!#N:milSx!}+a5aview!#R`[!uX,4RVal!}qa9sym!%F2%1!#3Rasentry!#3Rc!sm&!#@1k:!sok;I!w0k!#XJa3run!|+e!w,$!t_%!#5e;6length!#7}aregs!#5n\!y-+_reg!~te6reg_i!v^e7changed!soesr_pi!$J3\!#3Z%sr_i!#;cbinv!wnd4s_pc!sia9mem!#M#_!v2+_log!#Q|V7CatExec6wbytes!#PoRZ_to_le_!sc%!#Xb;div!%N[=N00!#=T@5bv_eq!$-49x01!#W476!#Zp$!#[4;tra!zIc6s!$Ov$!t179False!tP$!#[4;land_ones!#`PS2".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Section HcrcH.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_hcje HJ :=
    let X := fresh in pose proof HJ as X; unfold HCJE, LVR in X;
    destruct X as (HF & (G9 & G18 & G1 & G22 & G23) & G12 & G26 & G27); open_fix HF.

  (* InflGzHcrc2p's crc-call pins, plus the flags in a2 (var 47): the head stores read them *)
  Definition hcj_pins_h : list (Z * expr) := arm_pins ++ [(26, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 47%nat)].

  (** the binary's bit 9 of the 32-bit flags *)
  Lemma bit9 : forall f, (f mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9 = Z.land (Z.shiftr f 9) 1.
  Proof using.
    intros f. rewrite Z.shiftr_div_pow2 by lia. change 1 with (Z.ones 1). rewrite Z.land_ones by lia.
    rewrite Z.mod_mod_divide by (exists (2 ^ 22); reflexivity).
    change (2 ^ 10) with 1024. change (2 ^ 9) with 512. change (2 ^ 1) with 2.
    Z.div_mod_to_equations. lia.
  Qed.

  (** the memory after HCRC's two header stores *)
  Definition hcrc_mem (s : inflate_state) (M : word -> option byte) : word -> option byte :=
    wbytes (wbytes M (zw (cv_hd v + 68)) (Z_to_le_bytes 4 ((is_flags s mod 2 ^ 32) mod 2 ^ 10 / 2 ^ 9)))
           (zw (cv_hd v + 72)) (Z_to_le_bytes 4 1).

  Ltac hcall_close HR Hfr :=
    unfold HCALL; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | lazymatch goal with |- getr _ ?n = _ => let G := fresh "G" in symex_reg HR n as G; rewrite G; first [reflexivity | f_equal; lia] end
          | match goal with |- ?G => idtac "HCALL LEFT" G end ].

  (** + 0x13a8 .. the crc32 call, no check (wrap & 4 = 0) or it passes: the header stores on the way *)
  Lemma hcrc_B1_h : forall s c r1 R M hb g,
    cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g ->
    (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x13a0))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (hcrc_mem s M) s6p_rom)
      /\ HCALL v (irset_bits (irset_hold r1 0) 0) R1.
  Proof using C.
    ltac2:(KReplay.run1z (kr_t_InflHdHcrcp ()) [] "#8Fwp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&!sX$@O1S1AO1pB1!ty%8Ag009Og00:hS1Bg00;AS1Cg00;[S1Dg00<9S1Ep,1vO1g00=FS1FO3!s2%dS1Gf3Q!sE'f2f1O4g00?0S1HQ1CQ!sg$?JS1Ig00?hS1Jf8!sa$AAS1KQ!uA%LO2Q1FO3!sW+A_S1Mf6O1Q!s^$C8S1Nf8O1Q1KQ11!s%O!vP&OO1S1PO1S1QO1S1RO1!s$7S1SO2O3O2g00DRp,1vg00E`S1Tf9f8f7O3f5O3g00G6S1U!sF&HES1Vg00HeS1Wf:!uS$J?S1X!t{$!w{,Y!s6$!wr$ZO2S1[O2!s|&5g00J\S1\g00L0S1]!w2+M=S1^!vy&9!tH$NJS1_g00NeS1`Q1FQ1Jf<O1!u%$OAS1a!s7&!t;$!x_$bO2O2Q1_Q!sV&Nf=O1O2Q1a!s2&Q1XQ!tl&!y[$cO2S1dO2O2f3Q!u]%Q1VQ1Wf>O1Q!u-$=f<f;O5Q!tY$O]S1ep,1vf<!t7&_!x7$=g00PiS1ff<g00QkS1gQ15!v4'1!xj&hO1S1iO1S1jg00RNS1kO3S1l!uH$RjS1mg00SoS1n!u-$1O3!t-+Q1ff<Q!s|,1Q!st%oO1S1pQ!so%qO2Q!sj$UHS1rg00UeS1s!w$+W2S1t!v0%!t&@3O1!sw&u!sw'XJS1v!tcG1Q!~<%wO1S1xO1S1y!sr&z!sr$Q1M!sm,!sj7!~^+!{7,{O1S1|O1S1}O1S1~!sw%20!tk'YcS21!s|'O2!s$%!ts<|O1S22!sj&3!tc&!xa$?!xa&!uZF{O1S24O1S25O1S26!su&7!su&rg00[<S28!wB+\IS29!wB'S2:!uu=!s}%;O1S2<!s}&=O2Q2:!uR'g00]bS2>Q1!s%%_g00^<S2?g00_@S2@g00`HS2Ap,2fxf>g00aJS2BQ1<!w$12!w411!s211!|b%2C!#3</2DO!#3O22EO2S2Ff=g00b0S2GO5Q!tK'0Q!tF<!t@+1!s;12Q1OO1S2HO1S2I!t<3!tF/JO2S2Kg00c<S2LfAf!vF$GO!#4f$dXS2M!#4f%ehS2Ng00gDS2Of?Q1F!#7+$2f0O3O2i202R1pB0120O2f0Q!~B&>!~B1Q1ff?Q1l!xS&nf@!tX$3!sG3q!xt'Q!}3'Q1t!sS$2!sU7!|s%Q1v!sv;!|H,!sG+!sD,!{m&Q21!sD'!{h8?Q!{R1B!{R;?Q!{+,Q!{#'Q29!u6'S2P!tO2!w<$P!tF'!vO3@!vO$S2Q!vR&A!uZ6@!vR$S2R!vU6A!vU8@!vU$S2S!vX&!s|:zO2S2T!v[&A!v[3@!v[$S2U!v^&A!v^>@!v^2C!v^;@!v^$S2V!va6!uB&S2W!tU2=O2S2XQ2W!tL%Q!~;-Q2?Q2@!|_+BQ2FfAQ!|s3KQ2LfEfA!{g+Q!{b%Q2NQ2OfC!{X3!{R/!u3-B!{D/C!vr6B!{D;C!wm8B!{D/!sv:!{D,C!wg3B!{D/C!wd>C!u-/D!t66C!u-;D!u-8C!u-/!sv:!u-,D!u-3C!u-/D!u-/!sk0D!yj2G!yj;D!}J;E!yg'Y!tM/D!}J&Y!ydDFQ2FfE!yd9IfE!yd:G!yd;!#H6$f0!tY,E!w_/F!vg6F!w_;G!w_8F!w_/G!sv9!w_,G!w_3F!w_/G!w_<G!tc;H!tc8G!tc/H!tc6G!tc/H!tc3G!tc/H!tc,!si0H!yB2K!yB;H!yB;I!yB'Z!tK/H!yB&Z!yBDJQ2FfI!yB9MfI!yB:K!yBMI!w<;J!w<8J!w</K!w<6J!w</K!w<3J!w</K!w<:K!t2/L!t26K!t2/L!t23K!t2/!sD&!t02L!xF2O!xF;L!xF;M!xF'[!tI/L!xF&[!xFDNQ2FfM!xF9QfM!xF:O!xFMM!vc/N!vc6N!vc/O!vc3N!vc/O!vc8O!sg/P!sg3O!sg/P!tN6P!wJ2S!wJ;P!wJ;Q!wJ'\!tG/P!wJ&\!wJDRQ2FfQ!wJ9UfQ!wJ:S!wJMQ!v@/R!v@3R!v@/S!v@6S!v@2V!v@;S!v@;T!v@']!tG/S!v@&]!}26T!tB2W!tB;T!tB;U!tB'^!tB/T!tB&^!y]$!wZ=VQ2FfU!wZ9YfU!wZ:W!#BH>!tQ'V!uQ2Y!uQ;W!uQ;X!uQ'_!uQ/W!uQ&_!|04X!so;Y!so'`!so/X!so&`O3!v@>ZQ2FfY!v@9]fY!v@:[!v@GZ!t~;[!#8Z+!sR'[!t{%!sR5\!sR'fM!#O8&\!v62]!#T%&Y!#Sq%a!sp$g00h`S2bg00i=S2c!#:&&!#Q|0!#QY$dO1S2eO1S2fO1S2gO1S2hO2S2iO1S2j!x@2!t?+b!t?&k!t?'jJS2l!t7%O1S2m!s_;!tR%4O1S2nO1S2o!so&p!so'kVS2q!so,r!so>wO1S2s!sg&t!sg'lcS2u!sg,v!tXA!sj$!s'$x!so&y!wT,l!vX71Q!u0%zO1!s$%S2{O2S2|O1S2}!t<>QO1S2!#[E%3!#[E'n3!#V<0!#Wq-RO1S3!t4&!s$,S32O1S33!t9=2IO1S34!t9&5!uG&!u;%P!si%6O1S37!t|>1!#\Z$38O1S39!sq&:!u++QS3;!~O4!vz1!vE$3<O1S3=!sf&>!tY,!#Y-41Q!ub7?O1S3@!twA3O1O!#a'%3AO2Q1fg00oaS3B!x/&3AO2S3C!}-/!si+L!s_&D!s_$Q!sZ,DO2S3E!#H1&!s$/!#3\=_Q2Ff^!#3\8bf^!#3\9`!#3\F_Q!~>$!}K4`Q!}=$!}&4`Q!|d$!|Q4`Q!|;$!|$4`Q!{b$!{&4`Q!zl$!z/4`Q!yq$!y\4`Q!y>&Q!y96`Q!xs$!x@4`!wj$Q!wj1`!wK$Q!wK:!se/a!uz:a!uz:a!uz:a!uz:a!uz:a!uz:a!uz?a!uz:a!uz7a!uz=!zE>cQ2Ffb!zE9ffb!zE:d!zEGc!w1:d!w1:d!w1:d!w1:d!w1:d!w1:d!w1?d!w1:d!w17d!w1>!sc/e!u`:e!u`:e!u`:e!u`:e!u`:e!u`?e!u`:e!u`7e!u`;!yi>gQ2Fff!yi9jff!yi:h!yiGg!vo:h!vo:h!vo:h!vo:h!vo:h!vo?h!vo:h!vo7h!vo<!sa/i!uF:i!uF:i!uF:i!uF:i!uF?i!uF:i!uF7i!uF9!y5>kQ2Ffj!y59nfj!y5:l!y5Gk!vU:l!vU:l!vU:l!vU:l!vU?l!vU:l!vU7l!vU:!s_/m!u+:m!u+:m!u+:m!u+?m!u+:m!u+7m!u+7!xY>oQ2Ffn!xY9rfn!xY:p!xYGo!v;:p!v;:p!v;:p!v;?p!v;:p!v;7p!v;8!s]/q!tj:q!tj:q!tj?q!tj:q!tj7q!tj5!w}>sQ2Ffr!w}9vfr!w}:t!w}Gs!uy:t!uy:t!uy?t!uy:t!uy7t!uy6!s[/u!tP:u!tP?u!tP:u!tP7u!tP3!wI>wQ2Ffv!wI9zfv!wI:x!wIGw!u_:x!u_?x!u_:x!u_7x!u_4!sY/y!t6?y!t6:y!t67y!t61!vm>{Q2Ffz!vm9~fz!vm:|!vmG{!uE?|!uE:|!uE7|!uE2!sW/}!so:}!so7}!so/!v4=p+01@Q2Ff~!v78p+01Cf~!v:9p+01A!v=F!t2%!u28!si%!u55!s>&!u8-!s[2B!s[:B!s[,!ukADQ2F!uT$!un<G!sE$!uq=E!uqJD!ty:E!ty,g010np,1vp,1CO2g012<!#V]/!#Wg+!$9g$g013=S3F!s<-O2d!yJ$1g013`!ss,!vX$`Q1rQ1rg014mg016>S3G!t6$7OS3HO2Q!#a-&!sV&a!s7+!$>D,RO1S3IO2S3JO2!uA$DQ1VQ!#ai/9O1S3KO2S3LQ1FO3S3MO2S3N!t;$8b!te2aQ1FQ!#`O'2S3O!s='r!s=+Q1KQ2fO1S3PO2Q!tI2!sJ+bO2S3Q!tA&RO2S3S!tA$9o!tA8l!tA,T!tA-!#`Q912Q2g!#\W0UO2S3V!t]3!sf'!ux%W!t]&XO2S3Y!t]$;;!t]88!t],Z!t]-!#f^&!$D$&!uv&S3[!xC'L!sB-S3\!s_$]!x#02~O2S3]O2S3^O2O2S3_!tX$<H!tX7!#z%&O2S3`!tX,!#z@+^!tX2a!tX'F!sB-S3b!s_$!s7&Q!tM%c!tM%d!tM$=Up!z`4Fg01>bS3e!t2+!tO+!s:'g01?oS3f!tT0Q1H!~}'DQ!sB'!wB&g!s='e!s=-!t$&!uk'!su-1`!sg-!{_%y!#:],!sU%!tn-!xh'!t,+3KO2!t2&!s$'g01A<!ud6Q!#hG'2S3hQ1`!s7+!z>${O1S3iO2S3j!sj$BL!vP9C[S3k!t`,aQ!s4'Q!$H{$g01Dj!sa2!sd,F:S3l!sd0l!sd0!sU2GGS3m!sU0m!sU5!sR&HTS3n!sR0n!sR0!tk&I!~s-g01K3S3og01KO!s=0L]S3p!~N,3P!s<$Mk!uO-3p!}7-U!sF$O9!uo/!{H%!|>-q!sZ$!|t5!$Rb&1PG!sf5!{L-rQ3p!|&7!sf+QU!tn1!y=,!z1+g01Rc!ua0T2S3sQ2b!s%$!#6Z&3GO2S3tQ3HO2S3u!{z$G!s4&v!v604g01U4!tF/sQ3uQ3v!v<04g01VC!sL/q!sO-!v144!uI+WR!s[/r!s[,!u~5!s[,Xa!t^7!v+54g01Z0!sR1!uR-!u84[?!sR>!u;5g01\N!sX=!u86g01]]!sX=!u89^lp!vv3!u/-!v|@`!#8n-!v|%!sa/!w&?aJ!tv2!s^-!tv9bY!sX2!tg3!v0:chp!uV4!sa4!tA6!ty+e7p!u\3!t84!sg@fF!sg-1`!#@;61Q1x!#=A$wO2S3x!|i$g!#9l/`Q3VQ3u!s@$h!t3$Q1Tp+01jp+01ip+01hO3p+0!#C6$`!us$j4!s7$O1g01kG!s[-k!s`,O3S3yp+01gp+01a!s^$l!sK$g!w]+g01md!yc-!#9K'S3zg01nog020JS3{Q3yO1!$_0'O2O4g021_!tH-l!tM,O3S3|!u/$p+01b!sR$2nS3}Q2@!s=$Q2|Q1Yg0242S3~Q3~g024QS40!vJ$4!#~633<O1S42O1S43!#A2$g0250S44Q1Dg026CS45Q3{Q3|!sE$2O7g027\!tm-m!tr,O3S46p!v{'cO4Q!th+i!#B_A38!#B_-O2Q1YQ!t}51iO1S47O1S4!sV&Q!tx'8kQ3{Q46!tu-:D!tu-n!tz,O3S49p!x='d!tu/j!tuB11Q!#~&+!tz,LQ!w3$Q4!w+$:O1S4;!sd-!$VM,2w!sd1!u6+;TS4<!u9$9!u9-<n!u9-o!u>,!zv%!y'$eO4Q1BQ3gO1S4=!uA,l!#AK,!#Jw%3~Q40!}%-!tK+>!tH$!t4$20!t9,O3S4>!t\'!}T'2?W!tb$4>p!xg'f!va/l!#34,!tF2!#3D'!tF'@dS4?g02B>S4@Q!t:,g02CS!up,21!tg,O3S4Ap!x:'g!tH/m!#3m,!tH3tg02DaS4BQ4A!w>0F6Q4@!s;&!tI&GQ!tI-2!tN,O3S4C!wJ+h!}4$H^p,1v!s;$!sn$CO1O3g02Ik!sj-3!so,!x#%!v}$i!sg$K8!sg'oO2g02LH!s_-4!sd,O3S4D!u}+j!sb$MWS4E!us%20Q1rQ3tQ1KQ43O1S4FO2!zT&!zZ&;O1S4GO1S4HO1S4IO1S4Jg02NZS4KQ4BQ4!$N^$5g02P2!tT-5!tY,!u5$!v,$1k!tQ$QBS4L!s:$!#>4$!us$R!#67,26!si,O!v#+1lO4Q!s_%2!#@m/3g02SW!se-7!sj,!se%!v_$m!se+3!#>t/3g02Tg!se-8!sj,!se%4!wr$!se+4!#;K53g02V7!sk-9!sp,!sk%5!wv%4Q4=!sn&6!#:o53!|A%!y3%1\!#<f,!t8&!s}$!#Y$%!#JQ$!t8$9O1!#Jf-!z,$!s;-!#K[$r!sS,!sH1!#?\&!s}-1t!s}7v!s}9!sS+!sH1^!s}0!$qg$2WGS4M!sU+!tH1!t6%!si'Q4K!ss-`!s5,!#G~,!tl+2b!sF/!tT/!u?2!vV+1!s>-a!s5,Q1c!#K}/Q1M!sO0!s5+!#ST&!sn,!s$9!#\c?2:!#\c$29!#\c:2=!t-%!#\c:2;!#\c>!y9-;!y97<!y9:<!y9+<!y9B<!y97<!y9:<!wc+<!y9;Q!y4%<!y4@<!y4+<!y41<!y4B!tO4!u:2!y41<!y41<!y4<<!y41<!y42<!y4>!wW2=!wW:=!wW+=!wWB=!wW7=!wW:=!v-+=!wWB=!wW@=!wW+=!wW1=!wWB!tO4!u:2!wW1=!wW1=!wW<=!wW1=!wW2=!wW;!}cA>!}c&=!}c<A!t+%!}c<?!}cD!xS%?!xu:@!xu+@!xuB@!xu7@!xu:@!wL+@!xuB@!xu@@!xu+@!xu1@!xuB!tO4!u:2!xu1@!xu1@!xu<@!xu1@!xu2@!xu<!w@5A!w@+A!w@BA!w@7A!w@:A!uo+A!w@BA!w@@A!w@+A!w@1A!w@B!tO4!u:2!w@1A!w@1A!w@<A!w@1A!w@2A!w@9!}5AB!}5&A!}5<E!t&%!}5<C!#qWA!x^-C!x^+C!x^BD!x^7D!x^:D!w5+D!x^BD!x^@D!x^+D!x^1D!x^B!tO4!u:2!x^1D!x^1D!x^<D!x^1D!x^2D!x^:!vi2E!vi7E!vi:E!u@+E!viBE!vi@E!vi+E!vi1E!viB!tO4!u:2!vi1E!vi1E!vi<E!vi1E!vi2E!vi7!|GAF!|G&E!|G<I!t$%!|G<G!#:VD!us$G!x/7H!x/:H!v^+H!x/BH!x/@H!x/+H!x/1H!x/B!tO4t!t}1!x/1H!x/1H!x/<H!x/1H!x/2H!x/8!vR2I!vR:I!u%+I!vRBI!vR@I!vR+I!vR1I!vRB!tO4t!t}1!vR1I!vR1I!vR<I!vR1I!vR2I!vR5!{YAJ!{Y&I!{Y<!t6&!{Y<K!{YE!u}$K!wp:L!vG+L!wpBL!wp@L!wp+L!wp1L!wpB!tO4t!s2-!wp4L!wp1L!wp<L!wp1L!wp2L!wp6!v;5M!tj+M!v;BM!v;@M!v;+M!v;1M!v;B!tO4t!s2-!v;4M!v;1M!v;<M!v;1M!v;2M!v;3!{'AN!{'&M!{'<Q!s|%!{'<O!#A#F!ur%O!v0+O!wYBP!wY@P!wY+P!wY1P!wYBP!tO+P!wY-P!wY:P!wY1P!wY<P!wY1P!wY2P!wY4!ud2Q!ud@Q!ud+Q!ud1Q!udBQ!ud+Q!ud-Q!ud:Q!ud1Q!ud<Q!ud1Q!ud2Q!ud1!z=AR!z=&Q!z=<U!sz%!z=<S!z=D!w&%S!w&@T!w&+T!w&1T!w&BT!w&+T!w&-T!w&:T!w&1T!w&<T!w&1T!w&2T!w&2!uD2U!uD+U!uD1U!uDBU!uD+U!uD-U!uD:U!uD1U!uD<U!uD1U!uD2U!uD/!yFAV!yF&U!yF<Y!sx%!yF<!$~>?!vb-W!vb+W!vb1W!vbBX!vb+X!vb-X!vb:X!vb1X!vb<X!vb1X!vb2X!vb0!ta2Y!ta+Y!ta-Y!ta:Y!ta1Y!ta<Y!ta1Y!ta2Y!ta,!xCAZ!xC&Y!xC<]!sv%!xC<!%$A?!v#-[!v#+[!v#-[!v#:\!v#1\!v#<\!v#1\!v#2\!v#-!t45]!t41]!t4<]!t41]!t42]!t4'!w3A^!w3&]!w3<a!st%!w3<_!|PE!uR'_!uR1_!uR<`!uR1`!uR2`!uR'g02X^!s>,a!sw$g02YES4Ng02YeS4OO1g02ZQS4PQ!s3&[1S4QQ1D!s3%OS4R!s3+mS4Sg02\QS4T!s;']<S4Ug02][S4VQ4Vg02^;S4Wg02^[S4X!#sm$_FS4YQ1D!$L:+S4Zg02_iS4[Q!sA&YO2S4\O4g02`PS4]O7g02a0Q!t;&Q4WO2S4^g02aRf0f2g02bDS4_g02b^S4`g02c>S4aO2S4bQ1CQ!s9%^f0f2O2Q4aO3dg02dJ!t<$Ff1O3O4S4ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wA$!$Ng&YO2f0i247__arith!sI$4Q4N!vm$Q!vu&Q!vp&Q!vk&Q4S!uL,UQ!vW$Q4WQ!vM$!v,'FO2S4!u#$iS4e!s<'cO2S4fO4Q4]O7Q4^Q4c!u-%!tz%!tq'!yF%!sS$gf0!td%O5!yu,!x|%!y^&!yT-b!ys%d!$@r+2ePS4h!sH4!$Ab$!wy$i!{-0c!sF/!t$-d!zV%!#|@%!s+$!tu'!sl$jQ3og02f8S4k!s\,eO1f1O3pB0000i252Ha!|Q$5Q!sW$!sh'X!sX0!t60!sR$!u6$!v,%lQ4iQ4g!tp'd!ta1S4m!t$&!tT%1c!tM,!tG%S4n!tJ1d!t;1S4o!wo$D!{`%f\S4pQ4Og02g<S4qg02ghS4r!sD%hQS4s!xb$GO2S4tQ!s?$Q!s:&:O2!s1'0O2S4uO3O3g02i:S4vO2!y|'O3Q!}u,ifS4w!t'%jDS4xQ1Df2O2S4yf1Q!s5%3O2O4Q!~6,jbS4z!zN9!s=:!z|>g02kFS4{!uw$2!~K+|Q4[Q!zv+S4}g02kiS4~Q4V!{vD!ss%!%1P%2S50Q4[g02lKS51!sG$\Q1<O3S52!t-&O8Q!t$+!u98g02lnS53!uUTQ4dQ4e!ta'3O2S54!uK'55!saA54Q4[Q50!ts'7!tsBQ!tn^|!#3$'}!t6-!sw:!u/J!v|'S56O7S57O8O8O8!#42:i264__x!%gp$6i274__x!#;F$7i284__x3!s4$8!|=+Q1af!#4E$S58Q1af3!|l$S59!#36&!#;P%f!xu$:!sV$f3!#;k/f!wZ$;!sd&!#</'5;Q59!~I1!}k-6!s+$7!s+$8f0!#3V/gO1O2!s2,!#<d%gO1f5f6f7O6!#6[$i296__sat!uu%9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<i2=1H!s1$=!#>/2a!#>/0aO!$Sg&p+02\Q1Gp+02`!$Dp'p+02_p+02^O4!sq$!#5?$!$E6'S5<!s=$!#Vn$V!s@+!$_J$5=Q1FO3S5>!sb'r!sH,!$9I$JO2S5?Q1_Q3p!sB1S5@Q1_!$5g%a!sB03!s?$!$:J&!s}11!sa$AQ4;g02mRS5Bp!#AG%5!s\?!t}$CQ4Jg02nhS5D!s\G3KO2S5E!t:$30>S5F!s\H=O2S5G!s\%1VS5H!tpH~O2S5I!tp$32jS5Jg0345S5K!wx$O1g035@S5L!ss'2!suAZO2S5M!tS%6WS5N!tSHKQ47!xf%O!sa%82S5P!saK2O1S5QO2S5RQ4JQ!u9$9MS5S!u9,:XS5T!u9J!$G8$}O1S5U!tc%V!tc%;nS5W!tcJ2eO1S5XO2S5Y!tc+=HS5Z!tc,>SS5[!tcJcO2S5\!tV%?lS5]!tVJ!$IJ$!%xc&S5^O2S5_!sn%AFS5`!w'K8O1S5aO2S5b!sd%B\S5c!sd0!~r+!{M,!~r$!s5+!$`^5Q!y8,!sR%!s5'!%Sg$!sR2P!sR1P!sR?W!sR1W!sR?]!sR1]!sR:g03D2Q3]O1S5dQ!~a,!s\%!s5'Q3]!t015dQ!}y,!sR%F!sR?H!sR1H!sR?`!sR1`!sR?c!sR1c!sR4g03DOS5ep!xp$!~a+Q!~\,3Q1_Q!sG+!|o'Q!|j,3!sD,!{P'Q!{K,!%8y1!s$O!#Re@d!#Re%c!#Re;g!sE$!#Re<e!#Re=!#:+$!#9e$!#9L$!#9;-d!#9;=dQ5AQ4;!y3&b!|v4dQ5C!~}$D!sF<E!sf$F!sF<G!sF$H!sF<I!#4,$!x=&c!x=+b!#3{5dQ5M!su$N!su<O!sF$P!sF<!#7%%!y3&c!y3+!t=:V!su$W!su<!#6;%!yd&c!yd+!su:\!su$]!su<_!sF$`!sF<b!sF$c!sF01!#5,0b!#5,0b!#5,>b!#5,0b!#5,>b!#5,0b!#5,>b!#5,0b!#5,>b!#5,0!sR7!#4{'b!#4{0b!#4{>b!#4{0b!#4{>b!#4{0b!#4{>b!#4{0b!#4{>b!#4{0!sR1!#47$d!{_83!sG0!zi63!sD,!z86!#4v^!#3P=e!#3P=e!#3P/c!z{4e!#3P/!sF8!#3P,!sF8!#3P,!sF8!#3P0d!vo+c!}B6e!#3P/!su8!#3P,!sF8!#3P0d!we+!t=:!#3P,!su8!#3P0d!x>+!su:!#3P,!su8!#3P,!sF8!#3P,c!#3P9c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P>c!#3P0c!#3P5e!{_83!sG0!zi63!sD,!z86!#3P[!#AF@h!#AF%g!#AF;k!sE$!#AF<i!#AF>!#4n9h!#4n=h!#4n/f!|A4h!#4n/!sF8!#4n,!sF8!#4n,!sF8!#4n0g!x5+f!~`6h!#4n/!su8!#4n,!sF8!#4n0g!y'+!t=:!#4n,!su8!#4n0g!y\+!su:!#4n,!su8!#4n,!sF8!#4n,f!#4n9f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n>f!#4n0f!#4n5h!{_83!sG0!zi63!sD,!z86!#4n\!#3H7i!#3H=i!#3H/g!zs4i!#3H/!sF8!#3H,!sF8!#3H,!sF8!#3H0h!vg+g!}:6i!#3H/!su8!#3H,!sF8!#3H0h!w]+!t=:!#3H,!su8!#3H0h!x6+!su:!#3H,!su8!#3H,!sF8!#3H,g!#3H9g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H>g!#3H0g!#3H5i!{_83!sG0!zi63!sD,!z86!#3HY!#A6@l!#A6%k!#A6;o!sE$!#A6<m!#A6>!#4f3l!#4f=l!#4f/j!|94l!#4f/!sF8!#4f,!sF8!#4f,!sF8!#4f0k!x,+j!~X6l!#4f/!su8!#4f,!sF8!#4f0k!x{+!t=:!#4f,!su8!#4f0k!yT+!su:!#4f,!su8!#4f,!sF8!#4f,j!#4f9j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f>j!#4f0j!#4f5l!{_83!sG0!zi63!sD,!z86!#4fZ!#3@1m!#3@=m!#3@/k!zk4m!#3@/!sF8!#3@,!sF8!#3@,!sF8!#3@0l!v_+k!}26m!#3@/!su8!#3@,!sF8!#3@0l!wU+!t=:!#3@,!su8!#3@0l!x-+!su:!#3@,!su8!#3@,!sF8!#3@,k!#3@9k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@>k!#3@0k!#3@5m!{_83!sG0!zi63!sD,!z86!#3@W!#@~?30!#@~%o!#@~:33!sE$!#@~;31!#@~>!#4^+30!#4^<30!#4^/n!|1330!#4^/!sF8!#4^,!sF8!#4^,!sF8!#4^0o!w}+n!~P530!#4^/!su8!#4^,!sF8!#4^0o!xs+!t=:!#4^,!su8!#4^0o!yL+!su:!#4^,!su8!#4^,!sF8!#4^,n!#4^9n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^>n!#4^0n!#4^430!{_83!sG0!zi63!sD,!z86!#4^X!#38'1!#38=1!#38/o!zc41!#38/!sF8!#38,!sF8!#38,!sF8!#38/30!vW+o!}&61!#38/!su8!#38,!sF8!#38/!t=%T!t=>!#38,!su8!#38/!su%[!su>!#38,!su8!#38,!sF8!#38,o!#389o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#38>o!#380o!#3851!{_83!sG0!zi63!sD,!z86!#38U!#@n@4!#@n$33!#@n;7!sE$!#@n<5!#@n=!#4V$3!#4V=4!#4V-32!|%44!#4V-!sF9!#4V+!sF9!#4V+!sF9!#4V03!wu'!sS$2!sU5!#4V+!su9!#4V+!sF9!#4V03!xk'!t=;!#4V+!su9!#4V03!yD'!su;!#4V+!su9!#4V+!sF9!#4V+!sF,1!#4V/!tH%!#4V'32!#4V=!sR-!s5'!#4V;!sR-P!sR?W!sR1W!sR?]!sR1]!sR;!#4V&!sR-!s5'!#4V;!sR-F!sR?H!sR1H!sR?`!sR1`!sR?c!sR1c!sR5!#3o$4!{_83!sG0!zi63!sD,!z86!#4VUg03E!sf$5!%ej,zp+039!#3F'f}O6!zM,5Q!%p}-!$TK$fQ4;Q1J!s]$O1O5g03Fjp+036!s|3:!s|,~!s|/6!s|0!$Qu$gQ4JQ1!za$:!s|&H:p+037!s|3;!s|+p+01@!t#/7!t#1XO2S5h!t#$!sX&!s~$IIp+038Q5f!u=&<O1f2O4!sn,!sB$!%nY'!sJ'!sc$J!{$$9Q5g!t|&=!sc3!sB$41!sE,!s^$L1S5iQ1!|:$!'Sv$g03LXS5j!&,;,!v~$k!|I&!&=i-!s7$!sE%l!s4'L!$j915mQ5j!t0&!'OE&!sR&!s;+!s8,[O2S5n!s4'V!sI&A!}P+!$lw/!$kg$3IO2S5oQ!$mh'3I!{`%1FQ3J!t\3p!$ko/3I!$ko35q!$ko/!sh0!sF$r!$m/&ZO2S5s!tF,1Z!tF+!u>%t!tI1u!$m:0Z!tI5v!sH&5n!tA1w!ua'wO2S5x!ua-w!ua,x!ua3y!ua1w!t>5z!ua1x!ua3{Q!$qz,3!%OE$!$qo03!%Ko+!$p_/3FO1!wv5!t]-!sL%G!$q_-!$qY@3GO1O2S5|!$q\2lQ4mQ4nQ4o!t|'~O2S5}!tx-~!vD,]!vD3~!te1~!vD460!vD1]!vD261Q5j!#4<16!{7'!s='O2S63Q!|4,W!tU264!|4$!$Z}'bO2S65!u|'E!sk,6!s:'!sH$7!s4&5=!sv38!tc$!&FG/69!tc'!&GA+6:Q!sk+3Q!sk3;!$z1adQ4[Q!$p|+0Q1:O1O3S6<!$z%B5t!$yv&i2>7__sat8!sH%>i2?!s7&!sS%?i2@!s7&!$jT$@i2A!s7&!$jU$Ai2B!s7&!$jV$Bi2C!s7&!$kO$Ci2D!s7&7!s7$Di2E!s7&8!s7$Ei2F!s7&9!s7$Fi2G!s7%9!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%Mi2N!s7&!tx%N!#=H$!y+&V!#7r/O2S6=!{b%6=!#@j&5i!#8R%?O!%+2&!zr%>Q5kQ!#7U-@!#7U6!%d}$!#7J4B!#7J85oQ5pQ5qQ5rQ5sQ5uQ5vQ5wQ5xQ5yQ5zQ!#3k1E!#3k6F!#3k,!~_0!#3\8H!#3\MH!#4V1!$~7+!v3%?Q4i!}n$!tK$6>O2S6@!|41A!#6f0K!#3H4B!tM0!sk%C!#3K0D!#4w/5}Q5~Q60Q61Q62Q64Q65Q68Q69Q!}Kv9!}K%E!}KC6@!}K'!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!$tc$I!s+$J!s+$K!s+$L!s+$M!s+$Ni2O!{Q&!}:%Oi2P!s7&!}:%P!{b3!{>+!w&%F!{b&!w:%O2g03MIQ1I!#As%!{F$LO2S6!%]q$g03MiS6!'sP%Q!s<%3S6IQ1BQ6!%WD$!sD+!sl+A!sl&!sS&J!sS$JO1!#T,@@!#T,%?!#T,;C!uB%!#T,;!&^bB!tq-B!tq1Kg03NIS6Lg03NjS6Mg03P3S6N!#DY%?g03Q:S6!t5$@g03R?S6P!yG$pQ1DQ2i!s/'!#;;&!s5&q!s51u!s501n!vL'!s6&s!sE1t!sE2v!s62M!s61!}u%!s6,4K!sF28!t[19!su2!v7$C!s6,!yT'C!yT&!s>-W!s>'1[!s>,!#X#'N!|x$O3S6QO3!s$Ag03R\S6R!s0$SdS6S!wd$!t,%2g03U3S6TO4S6UO3S6Vg03V8S6Wg03WAS6X!&6W/!s%b4JO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rQ3KQ!#L>&!uTJ!s`%sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O4S7!xe$!{_$XJS72Q4ag03YSS73g03ZEQ70g03[NS74Q1LO1O2S75Q74Q1FO1O4S76!sf%Q6WQ6rQ5XQ4J!u80!t9%7O1S78O1S79O1S7:O4S7;!s`&72g03\WS7<Q73Q7:!t+/=Q4NQ6M!yl$7>O3S7?O3S7@g03]7S7A!}^'!#Ov4C!s0/f6g03^BS7B!{X11D!#3#&!s9$DO1f0O3i2Q1zpB012Q!#>G2D!#?4&7C!#>J/D!#>J9F!sV+DO2S7E!#;v/7F!#>SG5j!}G&K!#7u&7G!t6'!s>'O2Q6C!#8M2M!sV+H!#FN17I!#?Q/J!xF%J!#?T2K!#LA9L!#LA4S7K!#?f5M!#?f4S7L!#?i;M!#?i4S7MQ6?Q6AQ6BQ!#>ZO1D!#>]4xQ1Df!ub$N!#>bH54g03^`S7OQ!%9_'!#>T:!uV$6S7P!ym+f0f0O3!%59$S7Qf0!y~&XO1O!sa%!#>~~!#>~,!s+$O!s+$Pi2R8__sat10!#@R$R!yH$!{z,XQ1Yg03_GS7RQ1bg03_dS7S!|n'O1S7TO2S7UO2S7VO2g03`DS7W!sj-7Vg03`gS7X!#?|,!sD'O2S7Y!yl$!sV-O2S7ZO2Q1_Q!sC3!y8%!tZ$!%L-,7!|d$\O2S7]!tR$aRS7^Q7YQ7Z!s+$]g03b;S7!sw$7YQ4_p-0Q7YO2O3g03baS7`!wp$D!t=$Df0i2S1x!x4$S!s9%Q1Dg03cFS7a!%;2$0O2O1i2T1y!sM$T!sS%S7b!#3{6Q4_!#3t/O2Q7VQ7\g03cdS7c!tK'!s%/X!tW$!tR'!s19X!sS&!t,$g03dJS7d!t|+dmS7eQ1X!t|&4O2i2U1m!sc$Ui2V1n!s1$VS7fQ1YQ1Y!tu'YO2S7gQ7UQ7[Q!tl87R!tlE!sJ$!tl+Q!tg'Q7eQ7R!tb,!t]%!tX'h!xI$b!tX'bO2S7iQ7T!x]'g03eQS7jg03f6S7k!ta-SQ7!tY<k!tS'Sf0O1!tC&SS7l!#8y+!%PV%!tG&!ys,mO<OBOBS7nO<O6!#8T%7CQ!#7YI7GQ7IQ7JQ7KQ7LQ7M!#6m%!zs%!#`0,7[!#6_'7\!#6P2!#`007[!#6I4!#`00!sh0!sF$r!#6:l!#60-!%GUO!%F\H!%Se%bO!%Fd'7s!%G`k!#OI'@O3!%It'!%Ga<!v|$6S7t!ta$!#4n%f0O2S7uQ1af0!za&v!#4^$!%G/%!#4V%!+=N$!wO06S7w!#8J'ZO!#;1%!t;%!#8O~!#8O9!s+$Ri2W!#8U&!us%Wi2X!s8'!tj%XO4O3O6O8Q2>Q4PQ1AO1S7xQ7x!v4$CQ1?Q7xO1S7yg03fUS7z!#Bn%@Q1mQ1rg03gVS7{Q!#MW$AQ!#MRjBO!#MR?!sE-v!s62M!s61!#?^$!s6,!#MR$!sF-!#MR6!su-!#De&Q!#M:+N!s9'!#MR6!#Dn&Q!#M9DQ6RO3Q!#M/$C!sb%2Q6TO4S7|Q6rO2S7}Q3KO2O!&_L'O4g03h[Q7x!zl%~O!'/8$Dg03i=S80f0O1Q7{Q7|Q70!+GY$i2Y2bs!{Y$YO2eQ!#RZ+Q6UQ71O4eQ6LQ6MQ6VQ76Q7?!#S\'7{!sI$5O2!s1'!#I/%2S81O3!sr46!sr1;Q7>Q!#I9-!#rh/!#tI+7Q!#I,%!s@+!#I+'!sI'0O!}k%QS82!#7Se!#63X7PQ!#Cj$!#hs&!#Ci_S!#fB%!~C`!%Pn0!#A~,7S!#RU$84O2S85O2S86O2S87Q7W!sX,86Q!#CH$66Q1!%P^,!sR%8O2S89!sE6!#C7/bO2S8:O2S8;O2S8<O2S8=Q7^Q66Q88!s+$<Q7!sj$66!#C'%66O2O3Q!#B~2!#=y&aQ7b!y>5!#=[&!#m9'Q86Q8;Q!#BG^!#AZ'7gQ85Q8:!#AO_!#@v'7iQ84!s/$jQ!#@\Kl!|+$bQ7i!#@&$O<O6S8>!{U~!{U5!#@T$!x=%?!#@T+8:!#@T'8;!#@T18@!#@T/8:!#@T38A!#@T/!sh0!sF$B!#@&d!%da@3j:S8CQ!#>o%Y!t1$FO2O3S8D!#gJ3RO1O3S8!#gJ&S8F!%a~B!#hTF!%cL'8G!#A'+7!%`o>!#@4%8HQ!|0&rf0!%[h,8I!wX%f1O2S8J!#@V+2!wr$f2!%][&!ws-!#@<%8K!#4t,fZfbO!#49$!#@:~!#@:?!s+$W!s+$!#?z/!#?r-7yQ!#?e2Q7}Q5XO2O1Q4JO4Q!#;V+Q!#;Q0:!#;Q$!#;K;;!#:W0!#]''p+03<Q1B!#;V0:O2Q81O3O1!so4=O4eg03j]S8!st&O2O6!s$%g03k>S8M!sW/!#^_%1Q7@O3O4S8NeQ8Ng03lFS8O!sh$!t/'@Q7|O3!sX'=!s/'!#_K'6!ss,!#_9+8P!#?R$S8Qf0O4Q!tL+@Q7|Q8QO4S8ReQ8Rg03mUS8S!u`$!'GG%3BQ2aO2S8T!'tt3!sD&kO2S8UQ2mO3S8V!sG6pO2S8WQ2rO3S8X!sG6tO2S8YQ2vO3S8Z!sG6yO2S8[Q2}O3S8\!sG530O2S8]Q3!u\$^!sG65O2S8_Q37O3S8`!sG6:O2S8aQ!'|c+!'#x-!'{?11!%`{$!s$8S8bO1S8cO3S8d!t66>O2S8eQ3@O3S8f!sG51lO2S8g!tW$np!#VR%!x4$h!sS6qO2S8i!{o&!+?h,!s_'2!sa%j!sa6uO2S8k!sa$v!t60l!sS6zO2S8m!sS$M!sS0n!wt6!wS$oQ1m!#HG%!sS+p!sS67O2S8qQ!+/r3!u8-S8!yP$s!sd6=O2S8tQ!sG%u!sG63O2S8v!t,$!#Hl&E!#f+&8w!te%xQ3oO2S8!y|$!u`${O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98!%mI$RQ8SQ8VQ98p+02N!s4$XQ97p+02J!s4$ZQ96p+02F!s4$\Q95p+02B!s4$^Q94p+02>!s4$`Q93p+02:!s4$dQ9!t0$6!s4$fQ91p+022!s4$hQ90p+02l!s4$jQ8~p+02h!s4$lQ8}p+02d!s4$nQ8|p+02`!s4$pQ8{p+02_!s4$sQ8zp+02W!s4$uQ8yp+02V!s4$xQ3op!&4P$kO4!s$C!wX,8TQ1mQ!#P4'B!#P4k!#u&,!#P46!sE-v!s62M!s61!zk+Q!#P4-!sF-!#P46!su-J!ys'!#P41E!#kg&99!sA&8w!#P$QD!sn%!#P$%9:Q6XQ6pO1S9;!+<r28U!w-&9:Q6r!sD4W!sD-XQ6sO1S9<!sL4Y!sL1tO1S9=!sL4[!sL+g03n0S9>Q6rQ74Q2{O!|7$?!sY4]!t#,74Q32O1S9@!sL4_!sL16O1S9A!sL4a!sL08bO1S9B!sL4e!sr1?O1S9C!sL4g!ug1uO1S9D!sL4i!sL,9>!sO$v!#wp$6w!ug%E!sY4k!t#1xO1S9F!sL4m!sL1yO1S9G!sL4o!sL1zO1S9H!sL4q!ts4|!ts&}!ts%IO!w=$J!s\0tQ!s72v!t;078O1S9K!t;&3oO!$KlCS9LeQ9Leg03o9S9MQ9:!~V%4pg040BS9NQ1Dg040bS9OO2S9Pg041kS9QQ1DQ9OQ1YQ9;O4Q4pQ9PQ!s=,bQ6r!s=52oQ9<!s=6sQ9=!s=6xQ9?!s=6~Q9@!s=534Q9A!s=69Q9B!s=6=Q9C!u-6jQ9D!s=6pQ9E!s=6!#i&%9F!sB6yQ9G!s=6~Q9H!uJ66Q9I!s=6<!s=92Q9KO4Q4NQ9PO1!#4SBO3S9RO3S9SeQ9SQ8S!yX$!#yS$iO2S9TQ1aQ2i!#B33!s%~!s%g;O1O1S9U!#Cd39V!s93!sG3WO1S9X!sLA!s$CS9YO1S9ZO2S9[O2S9!#Fr$_Q63!vn$!#;l&!sH%]O2S9^!sH':!sH$q!sH0_O2S9!#Ft$_Q3h!sH$!']|-OO1S9aO2S9bO2S9c!sP&!#wy%np!$%2&S9dQ1a!s8,Q1KQ!ug%eO2S9fO2S9g!sc1!'cQ+9!tF$!#=;'!th%!y;$j!sY1t!t>-k!sZ$!s8'Q!t6%lO2S9m!s[1v!s[-n!s[$v!s[1oO2S9p!s[1M!s[-q!s[$M!uP-12Q9Y!wU%rO2S9sO2S9t!sh0!#>r$!sh&uQ!&C@&!sh%cO2S9vO2S9w!s[0!#??$!s[&xQ1a!s8,!tz&yO2S9z!t81!'hl+9{!t7$8!vg0|O2S9}!sY19!t6-~!sZ$9!t60:0O2S:1!v21Jp!$Dp&S:!#[6$!s8'!#`u$:3O2S:4!s[1!#@z&F!#@z&:5O2S:6Q1aQ:5!y=$VO1S:7O2S:8O2S:9!sg&7EQ1aQ7D!sJ$XO1S::O2S:;O2S:!&5Y$!#bX3!ug$:=O2S:>!#I1$:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2Q8SQ9TQ9[!$222!+oQ&S:N!uk'!s>'!$227I!sV+OO2S:P!#^m/:Q!$22PN!vu+R!t6'!s>'!$227P!sV+S!#`71:T!$22/M!xV%U!$222!t#%1!$223O!sV%V!s|3W!$255P!$255:X!$25;!&g{%!#aK/:Y!#klXp-0Q!#z|n!#`j?!#b2$!s+%!&SF+!#9\F!'u&$5!#8ZA:ZO2!t#&2hO2S:[O3!t735!#:H%S:\O2O3S:]Q4e!#bN+g042KS:^!u<7f3O6S:_!&Fg-!&F9Cg042oQ!#dx$:[O3S:`O!&IK+!#cP>i2Z4__p!&EG$ZS:a!wq&!#3Q%rQ1rQ:Z!u_$Q:\O2S:bf0O2f!$cz+2bf1!v#&c!#|o0!s+$ZS:df0Q3N!$eP'p+02A!#cc~!#ccF!#3U%:NQ!~ZJ:RQ:TQ:UQ:WQ:XQ!{p^!{ss:_!|5X!$'+$!#jp'Q!zL:4O6S:e!&N70!s}?:`!$,/+!#8g$f!zIJ!zA%i2[4__p!#g=$[S:g!vP,1_f!#;b$af0Q3JO2f2O!#jv$Q:c!t;$!z<5!s+$[S:hf0Q3MQ1`Q:!'sF+O2S:i!zV2!zP%!zV~!zVAO4Q8SQ9^Q:MQ8SQ63Q9]!zj~!zjC!zgp8GQ:_O7S:j!#p{+5!y+IS:k!#4G,a!$28&:lf!x3$mQ5:!#4$6nf0Q3Y!#Hn'p+02?!#4$~!#4$~!#4$~!#4$~!#4$4!#xC13UO2O3!#4;1eO7O7S:o!#3{H!#4z$!#3p'S:p!ymI!#3k&q!#3k6!#x&$3U!#x&%!#3s$S:r!$9-$!#52$s!#3x<tf0Q3XQ3T!z=2!#3g~!#3gL`Q:LQ8SQ6:Q9_!zQ~!zQ@Q:kQ!}Z%S!#S$'p+02@!}Z~!}Z~!}Z~!}Z~!}ZIP!}Z;!}W+!}&Su!}&>P!}&0Q!|u?vf0Q3RQ3O!yX2!|u~!|uNcQ:KQ8SQ3hQ9b!#=^~!#=^~!#=^255Q!#Kf/!#=[Lw!#=[+7uf1O2!#=N9xf0Q3j!#^R'p+02;!~r~!~r~!~rh!~os!#<:C!&|#&3i!$O@'!#IvJ!$P#-9aO2!#IsOS:y!~q0`f0!tR%2!#<c%a!#Pp8zf0Q3h!yF~!yFV!~`&gQ:J!s/$dQ9fft!#9P~!#9PD!s%5!w2$!s%:4pQ4OQ4q!&|N0IO2S:{!s:1HO2S:|!s:'tQ!&|c$S:}O3Q!&|c0S:~!$fW+w!sU$!s+5Q!ys$f5!$fy%8O2S;0O4f3!sA'O4S;1f9!sF&4O2S;2O4S;3f1!sj22!t$1!sV$7O2S;4f6!s5&9O2S;5O4f9!t,,O4O4S;6!$@/^!$>b%!&{;$25!$Xq+;!&za~!&|Q$}O2S;8!t?+9!#U3:;O6S;:O7S;;!$AE_!#_S%!tK%oO2S;<Q54O3Q7O!s<'wO2S;=!#>z&!$BZbeQ;<!srJ!#5]:!v09<O6S;>!s[R=O6S;?!s[R>O6S;@!uaA;=!$FG3Q!|T$;A!#7='!'%J~!z}'18!z}-B!uH;?O6S;CO7S;D!t_~!t_%{O2S;!$ID';F!tb;@O6S;GO7S;H!tbw!#fV$!tb&7!vC-I!t_;AO6S;JO7S;K!~e}!'/U'S;L!tW;BO6S;MO7S;N!#=pUe!ub-O!'-R$O8S;P!s,%Q!'-d@!#>1,7!s+$8i2\4__x4!s4$\i2]4__x5!s4$]i2^4__x!sV%^i2_4__x!s^%_i2`4__x8!s4$`i2a4__x9!s4$a!#K5-i2b4__p!tH%bi2c4__p!t<%ci2d4__p!t<%di2e4__p!t<%ei2f4__p!t<%fi2g4__p!t<%g!#<AV!#]Q$8O2S;R!#wU'!s6%Sf:O2S;TQ1!$^d$rf8f2O2f7O!'?@%!#:G$UQ1_f>Q1_f?Q1_f@Q1af9!%X&%O!%XZ&a!sU+VfB!s:%;VfD!sD&`Q:bf9O2fF!sA&UfH!#B@$9!xG$!$Pk1!s+8S;W!sA8!'251!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!#O6-!s+$b!s+$c!s+$d!s+$e!s+$f!s+$gS;Xf0!uZ$Np+03[O!%_M$S;YQ3NQ3SQ3YQ3\Q3[Q3Z!#~@+!'P4&S;Z!#zX+!sA,!#|x$!sK$!'Yz%!$'\+!$'C'!+Ro+!tH,n!s^&fcfip+01Fp+0!sE$2>p+02?p+02@p+!+/=$3MO!#Dp$!#El~!#ElFjQ:I!s/$hQ9i!#[E~!#[EHd!$,]'p+02=!#[E~!#[E~!#[Eh!#3UN!#Hs96YO2!#Hp0J!s7+!#I2':|!#Hv%O3!#Hu4;[!#HuM;5O4S;\f3!s@&!#H'$!#Hy+]O4S;^f:Q;2O4f1!sl8:!sb'0f:!sb/_O4S;`!#I>2!s[,xQ1Df:O2O4S;a!sa/O4O4!#I6B!#HY[;9Q;>O7S;b!#G^k3<O2S;c!#JO&zO2S;d!#Gi/|O2S;e!#Gimd!#=Y'f!sugc!#H``!#Gh<!#c0H;e!#c$1S;g!#Az]!w0,;@!#H4H!#FuD!#E[D!#DDD!#C5,:p!#BX&!s$/!#BTL!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ai2h5__x1!$2P$h!s+$!#B3%!s+$b!s+$c!s+$d!s+$e!s+$f!#4{V;V!#?v%;O2S;h!#AA-9!#AA/:O2S;iQ;i!#A:%!#gb&5f:!#ga%!so$ifA!#AL2!s`$jfC!sH&jfE!#AL-!sD$kfG!sf+!%jj$f:!$#E0!s+Y!#ARZh!s+$!#AXGS;lf0Q!#A@/cQ3`Q!#A'8!$B1$Y!$b@'!s0$^!#A5O!#=M%fcfifyf}p+01Bp+!+Sx%!#A33!#<l$!#A3~!#A3FmQ:H!s/$kQ9lfl!#_y~!#_yr!#^|3!#^1-!#;a/9Q!#<e$m!#<%99!#=L%n!#^52!#;zd!#\;g54Q!#;E024O2S;o!#8&'p!tUDf!#:#Z>!#:AT!#ZhCoQ4[Q!#ZU'S;q!#9J$S;r!tt+;PO8S;s!#7nx!#7_MB!#R<Z;RQ!#Qv-2f8!#7[%!#P;~!#P;Bt!#5g2bQ3a!#5jG!#5`Pt!#Oo,!#5a%!#5\9!#Oi~!#OiLpQ:G!s/$nQ9ofh!#5\~!#5\r!#5_6!s+/!#KQ$!#Jb+u!#KAB!#6%$v!#6%';af:Q;_!#5gkb!#48Y!#_vC!#bZ'xO2S;w!#HO'!#49?wQ4eQ!#6H'!#Jia!#7T$;d!#l^'!#7I,x!#7I|!#7/>!s@;CQ!#6t&!tD[BQ!#gr$y!sg[FQ;J!tM]IQ;M!sd]!#g0;CO6S;z!t#-!#fP+!#Jv|!s+$!#JmNB!#eJ[DQ;VQ;!%&M$`f2f9O2Q1`f9f7!#J9$!#:N&9f3O2f8O3!#Jv,fAQ1_fB!#Iz$!#e<0;j!#e$&;j!#dy'k!#dy$_Q;ifJ!#JZ'e!#JZ~!#JZj!s+$gS;{!#;wP!$cr$!#Jc_v!#<%-qfy!#JdA!#:~$!#<-~!#<-FtQ:F!s/$qQ9s!#dq~!#dq@wQ:x!#j,%M!wE+!$_m,!+:C%!sD,fh!$5`~!$5`~!$5`~!$5`Y56!$5-Wr!$5-R;|!$5-/af0!&P%'af1!sw$!#313ZS;}f!+1e'!xm'!xy0g!$5;~!$5;MwQ:E!s/$uQ9v!|Z~!|ZI;Z!|J,fi!$>v~!$>v~!$>v~!$>vz!+3t-;~!#?x-~!|7J<0!|75!+,f$58!|06<1!|0+!#6,,!xm~!xmT!|0&zQ:D!s/$xQ9y!#Nj~!#NjP!#BP;!#tE':}!#sa2<2!#saN4!$=N1<3f8!sL24!s6'xQ1Df6O2S<4f8!#]l0!$=oB!s<&8Q;0O4S<5!sf/S<6O4S<7!#sV~!$<Q;:O6S<8O7S<9!#PSv!#_B%wO2S<:!$sj/Q;:!#slg<:!~0'<;!#N6]>!#Lg\FQ;?!#N3_@!#N3^;C!sd-55!#Ml~!#M`C!#MNMaQ1Ff7O2S<!%'<$`!s6+=f9O2S<!+9a$`f7f2O2f;O2Q;SQ1_Q;R!/#\&;Rf@!#pk-8O2S<?!$3W'SfD!s[$!#L|~!#L|'!#LpAS<@!#Ld1!+^M&!#L>/O2!#alC!#L`G!t$+!#L`%}!#LV7!#94$!$/+~!$/+~!$/+p!zmB!#9J9<3f8!#a0>8Q<4O4S<Af2Q<6!#`{h!#7N[;:!#`~F!#`F6!#mJ&!#3R~!#3R3B!#Z4+i2i4__p!$An$i!x-X<Q<>Q1_f;!#ZA$!#Z8%_f=!$@=-af8!#Yz2RfA!s0+!#}j%<?!#}j&;S!#}`$af8!#YzZ!#3ps!s+$!#Yb%!s+$iS<B!#Yh:1`!#3`,!#3;'!#44<!#YmO!#431!#Yf<!#3@$!#G$~!#G$F}Q:C!s/${Q9|!$?Y~!$?YH_!%BO'p+02>!$?Y~!$?Y~!$?Y~!$?Y4!#7M>!s1&4f4!#I0-f1Q!#HGh!#7=^!#H#V!$uW+!#H0$nO2S<C!$uZ2!#I%W!%>%$LO2S<DQ4eQ<C!#I%'>!#oFc?O7S<E!#H9]@!#H9_C!#H9_G!sd-!$:{2!#;c~!#;c9!#;I[!$:,&2f7!$:,,1`Q1Lf7O2f<!#;H+<<!#H=&<<!#H=07O2!#H:&<=!#ni$af7!$:#T!#;IyS<F!#;=2^Q3Z!#:y:!$S\O!#7A&!$S[%!$SQ9!#H-~!#H-E!#:v$:1Q:BQ8SQ9~Q:0fx!$9D~!$9D}!$oRD!$8F~!$8F1<!$#p%!$mE3!$b7T!~jF!$5qSQ!$3Z4!$\]&!{c:n!{mZ9!#Ch,!$\K'Jp!$\K~!$\Kd:4Q:A!s/$2Q:3!#vX~!#vXKJ!vp'1bO2!s5,p+03N!#m6~!#m6~!#m6~!#m6Y!&Tk/7s!#laJG!#la-!&Sf$af!wr%!#:c3ZS<H!#uk+!x7'!xC~!xCY!{p&9Q:@!s/$6Q:8!{p~!{pMV!#3e,6>O2S<I!&Qi$<IfK!#v%~!#v%~!#v%~!#v%|!',G'!$#iV:7!$#iR<J!#vX3!'+D$!||%:7!||9K!||+<I!y=~!y=O!|k&<Q:?Q8SQ7EQ:;!|k~!|kPW!#9`'[O2S<L!&[>$<LfL!|k~!|k~!|k~!|k~[Q!'AY'!|kX:!|kTM!$$E4[!|k-:!|k9N!|k,L!y=~!y=O!|k&>Q3oQ8SQ66Q:=!|k~!|kA!yNX!&SR-!%JxCS<O!x`$l!%Jh1S<P!&Rm-cO!s\%!}t~!}t~!}t^!wIZF!#Ze/!wICQQ1DQ8I!%TV1S<R!wI/[!wI~!wIHO4!&FaL!#|_%g043RS<S!&Fc%C!&FckDO!&Fc?!sE-v!s62M!s61!#Q[$!s6,!&-8+!&Fc=!su-!&+z'!s6%:5!s/&7D!&FQQE!so%!&FQ%<TQ6pO2S<UO2Q1aQ<UQ9Z!$r#'!&,}&<SQ<TQ6qO2S<V!sO&V!sO>sO2S<W!sO&W!sO>tO2S<X!sO&X!%Q>$!sO8uO2S<Y!sO&Y!%:u$!sO8vO2S<!']w%<Z!tI>wO2S<!&~^%<[!sx>xO2S<\!sO&\!sO>yO2S<]!sO&]!$ES$!sO8zO2S<^!sO&^!,Wo-!sO2{O2S<_!sO&_!tI>|O2S<`!sO&`!ul>}O2S<a!sO&a!sx>~O2S<b!sO&!&n#$!sO877O2S<!,S2%<c!#GV$!sO88O2S<d!sO&d!#>:$!sO89O2S<e!sO&e!uC'!&FzG<feQ<feg044WS<gQ<TQ4pQ9N!&lv$O2S<hQ9Q!&m+%6pQ9ZO4S<!~~$!s@0q!s@&j!s@4s!s@&k!s@4tQ9aO4S<l!s@4uQ9eO4S<m!s@4v!st&n!s@4w!sZ&o!s@4x!s@&p!s@4yQ9rO4S<q!s@4zQ1cO4S<r!s@4{!st&s!s@4|!tj&t!s@4}!sZ&u!s@4~Q1bO4S<v!s@377Q:7O4S<w!s@48Q::O4S<x!s@49!tP&yQ4NQ<hO1S<z!#5ABO3S<!|E$|eQ<|Q8SQ1!',<+!#5Y%Gp+03HQ40f0O4S<}!z%&}Q1KQ9UO1S<~!yd$=!#;g$!&H&$!sl;!&~[%!sq$=!&7c%=!#OM$O2S=2!si%S=3!sl@4!sg&4!sg&4!|-&S=5!sg'6!&<a$=7O2!&O#$5aS=8!-`7$Q4?p!&;Z&f0O2Q=0!#dx$SQ8SQ=3Q=7!sZ%76S=9!sZ'5p!'\G&!sZ%2!sZ/6Q3o!sZ%8KS=:!sZ'<!sZ25!sZ'!#=I&!u]2g049`S=;!#=0%E!#=0kF!#=0@F!#=01F!#=01F!#=01F!#=01F!#=0@F!#=01H!s6,!#[@&H!',{9H!#Qk&=<!#=QQ!yB%!#=Q&==!{$%3S=>!yL&>Q!zx%!zu9=;Q==!zn-3S=?!s_&?!zn&!s_?4!sZ&@!sZ&@!za&!sZ&!#7F&S=AeQ=Aeg04:fS=B!xg&D!xglE!xgAE!xg2E!xg2E!xg2E!xg2E!xgAE!xg2G!xg5G!xg:!&FH&!xdRF!sb%!xd'CQ!#5}140Q<~O4!s=3!'A{&:7!sB541Q::O4Q!#6M&S=DO2S=EeQ=EQ8Sg04<0S=F!&t\%DQ==Q9Qg04=9S=GQ4`g04>@S=HQ!'Xi$1cO3S=IQ7<O4S=JO4S=KQ1_Q!sh3Q!sc$Q=HQ7:Q5^!&C5,o!&A|%=LO3S=M!sp&NO4S=O!spG5aO3S=PQ4aO4S=QO4S=R!s^EaQ!t>%S!s^&!v~$U!#6e%VO2S=W!&K_$!{m%5fO2S=X!s4$!-u\-cO!&~+$S=Y!#PL%!&L''!&KS'=Z!sk&!s>+!&L'7!06j&S=[!$#c0S=\!#QDG!&L$'!&KP'=]!t3'!s>'!&L$7R!sV+^!tH3_!&L$/!&KP$=`!&L$2P!&L$9QO!'W44=a!&K}5R!&K}5=b!&K};R!tV%!&Ea05S=d!#^|~!#^|5!&;',!$TSE!&'52KO2S=e!'Fv+!#^DH=f!t}&:m!v8'rf!'}i$!#^>7=g!&;f4!&Hh~!&HhN=ZQ!{BJ=]Q=_Q=`Q=aQ=bQ=d!xL0!xd/!$'GE!x[Z!&:FI!xU,fO3Q4eQ5!#cnP!s+$[S=h!t{,:r!#4#$f!#3x,!xY5!s+$[S=i!&:37!&Ft~!&FtJ!#?<'1rQ7{Q==!'GT$=j!z}&!#6]%=j!u],O2eg04?GS=kQ==Q=IO2eQ4`p-0g04@MS=l!#7~&JO3S=mg04@jS=n!#8J,g04AoS=o!sO0pO4Q!sy&pO2n010!s#$20101eQ=KeQ8SQ=OQ=W!#8S,_O2S=q!tt&!$,Z'=L!#8S'r!{?f!#fD~!#fD<!#4nT5^O2S=sO3S=t!$b\&=u!#bgC=v!{8$l!#4k-!sq%w!{;1S=x!#by-eO2S=y!sq$!{%~!{%AS=z!#4h~!#4h>!xOZF!#4bR!xI$=LO2S={!#4m1S=|!xLE}!su$I!#4^'!|'+!xI1~!xI/]O2S>!+'<~!+'<3!s+$!#4LD7:O2S>!z^&>2O2S>!%X'$rQ>!~V/>4O2e!#3U&M!#4P'Q!#4K+NO3S>5Q!#4F/Q!#4A+!sE$6!#4A'>6!#4A5O!#4A$RQ=VQ!&xB$!#49$5b!#6#%S>7!u:&!#G<$2S>8Q!-7S%4BLS>9!tK+1mQ5_O1S>:Q4;O4Q4aO3S>;O2!{E~!{E~!#58G!#{19=u!|%P!vv%<O3S>=!#=s0!'J1F>>!|,&!'Im,Q1rf2!yy$!#;G&f2!t5&?!'J$<>@!|P0feO3S>!|4%!#C\~!#C\@8SQ>8Q>;!#;L~!#;L?!yY3!$X3%!y^,!xX?=sQ4eQ>!+C>C>8f!#4[_S>!sA%!w2`g04CLS>C!~1+!+]s$!#:?~!#:?~!#:?H=tQ<DO3S>D!#G~OS>E!#:4-Q=w!+8x%!#:52>FQ!#9~~!#9~FQ7Xg04D\S>G!#Ze'4;O2S>H!u4$!-GE&LO2S>IQ7`!#Zu%>GQ7SQ1`g04E6!'vD37mQ4;Q1L!'_p&!sd$JO<S>K!}b~!}b~4ZQ4eQ<D!}bDI!}bc!wv%!#?BaS>MQ1!-9u&5_g04EXS>NQ1<f0O2S>O!#Y5$>OQ1rQ5_Q7S!/Jr$>PO2S>Q!#=t$RfBf1g04FBS>!'7Z&5_Q!sm%1O2S>TO2S>U!sp$TQ>QO2S>VO2Q1_Q!s<+!t-%1L!#f/%>WQ7^Q>UQ>V!sJ4!'cs,LO1S>XO2S>YO2Q7aQ>UO1!'g+@>TQ>T!z-&!tg%ZQ>QQ>Y!'fu9r!'fuEr!sS&!+$P41r!+$P9>[Q5_Q5_!sZ&5_O2Q>PQ>X!'f`R!|M$!|B%\!'fa$f0O4S>]Q>W!#a12L!#`Y&>^!#=z&!s>'!#a17N!sV+_!#^l1>`!#a1PS!#`Y&>a!t3'!s>'!#a17U!sV+b!tH3c!#a1/!#_Y$>d!#a12S!#a19T!#a15>e!#a15U!#a15>f!#a1;UO!'-04>g!#S;\!#:T5!$pD%yf1!%9U,>h!$AAY!#?Y@tQ!-Jr0!#5J?|Q4[Q>D!$Ak4!tIW!%bx%!tIO8!tI,S>i!$`pH!|o'!#Fk$rf0!#Mc%j!',4$af1Q1rQ>j!#4A'!sQ%f1!'j+,rf!-G'$!#4`$k!#^837f0!#5\%GO2!#G;+EO3S>l!ta$!#8L[m!s/$!#8L_i2j3Hx!#9|$jO2i2k2H!+:&$k!#3e$O8!$:1,!#Po-!#I{$n!+yW,!#O7&Q!#O20>2O1g04FiS>oQ2bQ5a!#Jn$1S>p!#OD%O2O2e!#Q62PO4!#Qa4QO3S>q!#Qa;!sE$r!#Qa+r!#Qa5R!#Qa$U!$Ev%!#LX'5bO2Q=rO2S>s!#:_&a!#Vl$>t!uP85bO1S>u!#Q\-v!#Q\~!#Q\~!#Q\^!#`,E>!$kP&S>wQ=|!#QFHxQ!#QF4>?!#Q?,!#X3'!#Q<8yQ!#Q'~!#Q'KtQ>v!#FG~!#FG|><Q4eQ={!#FGCt!#FGbz!s/$!w2a!#P~-!,/S$!#ie~!#ie}>w!|&E{Q!#hw4aO2S>|!#PE2}Q!#hh~!#hhF!#UL~!#UL~!#ULF>=!#UL%~!#ULP?0Q!#UL->|!#UL9?1!#UL~!#ULH!#P-/bQ!#Ow1bQ>PO2S?!#A8$?3fBf1Q!#Oj+b!#Mw$?4!#N~%?!sL$5!#>q$!s<+!so%!#O`'?6Q7^Q?4Q?5!sJ3>XO2S?7!#OP$?4!#OPH>ZQ?2Q?7!#OE_>[Q5bQ5!+P>&5b!#Nl'!#N3/?8Q?!+Ny&>^Q!#M;I>aQ>cQ>dQ>eQ>fQ!#JTq!#J?x!#h3$!#J?P~!#J?4!#H|]aO2S?9!#H|/?9!#H|+!#H]6Q!#HDa?:!s/$!|``!s+$j!#Uc%!#H76!#@z%nO2Q>4!#H+%!#EZ8>nO1Q!#H#$=L!v/$O1S?;!#H#>S!#H#6TO3S?<!#H#;!sE$=!#H#'?=!#H#5Ue!$]u,g04GIS?>!su/!$Qh$!sx$O2S??Q=JQ4pQ??Q=N!s/'Q!s/'TQ4NQ??!'mH+S?@O4S?AeQ?Ag04HSS?Bp,2fxQ2@g04I`!$@]&JQ!+rq'Q4Ng04JoO1O2S?CQ6nQ4pQ4`Q4a!s/&7<!|;$`O1O3S?DO3S?E!so$?Q9OO1g04L5S?FQ70O1S?G!sA-Q?FQ7:O!+t/$!s9%!sk%HO3S?IQ9RQ<{Q?!uu$F!tj'!$DM]!$Bo,!$DM6!sE-v!s62M!s61!#WR$!s6,!$DM$!sF-!$DM6!su-Jp!$>?%4!$D5'N!s9'6>O2S?J!sA&:O!$DAES?KQ6R!$DB%H!so%2S?LQ6TQ2E!+}<%EQ2Gg04M;S?MQ74Q2JO1S?!yL$9OQ6X!#hZ%!s4$74!$B_,!1ek02D!'^K3?OO1S?P!sb&9;!sy-:O1S?Q!s7-;O1S?R!s7-GO1S?S!s7-HO1S?T!s7-IO1S?U!s7'r!t5'F!tz-F!u00!s4<5!s|,6^!s=+6XQ6_!s40`!s40a!s4+9D!s/'E!s/'C!sO-e!sO,?!t]F9B!s/'I!s/36XQ6l!sO,A!s=-n!s=,@Q4N!|C%3!s$ES?V!sEAW!'~D$NES?Xg04OLS?Y!$G1%4;!y$'!0@8$4Q4pQ?XQ!sG&^Q4;g04PSg04Q\Q2oQ9KO2!sV$hO1S?Z!$wp$NQ?X!tz%S?[Q3~Q79O1S?\Q!$KH$!$_Q'!$_@'!$_/'!$^v'!$^e'!$^T'!$^C'!$^2'!$]y'!$]h'!$]W'!$]F'!$]5'!$\|'!$\k'!$\Z'<y!s/&!$Md-9!+$t%!$Md6!sB74!s=::!s=9;!s=9G!s=9H!s=9I!s=9J!s=86Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=%!$dfF!s$cS?]Q4pQ=GQ=I!s/'M!s/'P!s/'SQ4NQ=G!#3&&^!s,%_Q4N!#A'%=G!#Bz$`Q?^Q4pQ9N!s%'OQ1DO2S?aQ7kO2S?bQ9OO2S?cQ9QQ!s4$!s/$aQ7kQ9Q!sV%!,-t$O4!+Pq%:O4S?dQ4pQ!s\D3KO4!+f8+Q70O!#55$c!#@L$eO3O9S?fQ8QQ4_Q9Ng04ReS?gQ4P!+N~$2S?!wP$!s9,Q!sU$O4S?iO2Q1CQ?hg04SoS?jQ2@Q!#BW%aQ?EQ?Ig04U1S?kQ2E!#AZ$g04V>S?lQ1DQ?KO2Q?@O5Q!+P<&8Q?iO3dQ4!#N6$=Q1mQ2EO1S?mO2S?nf4f3f2f1f0OL!,=H-g04V^S?o!$`5%G!$`5k!$d@,!#Bf6!sE-v!s62M!s61!#Bf$!s6,!#Bf$!sF-!#Bf6!su-Jp!,/j$Q!#Bf1J!$`59J!$`5XI!sb%!$`5%?pg04WdS?qQ?fO1S?rf0!+==%6Q15O1S?s!$=-'XiS?tf0g04Z1S?ug04[:Q9Rg04\CO2S?vQ?!$yB$7<O3S?w!+>%%1ff2f!y~$x!+MN%If1O2O!0G>%i2l1rpB112l!xV%]GS?y!#K/%FQ?pQ?fO4!,C84G!#Dz%F!,C82!+?>$!uP$^LS?z!uP&{O!#nx$_OS?|Q?p!sb$g04`WS?}!sJ&~O!,q5$!,de&i2m1RpB012m!,qv1!zH+H!zHlI!zHAI!zH2I!zH2I!zH2I!zH2I!zHAI!zH2K!zH5K!zH1=[!z9R!s~&!z9&@0Q!z+,?sQ!yF+!y=+J!y=/!y8+Q!y3+GQ@0!y3:H!y3&G!y39@0Q!x~%Q?|Q@0!sP%!xl4!xg%!,JV@I!t7&H!,JV;!s'$H!,JV<J!,JV>!z&1J!z&lK!z&AK!z&2K!z&2K!z&2K!z&2K!z&AK!z&2M!s6+7H!s?'!#5=&M!#5=X!w<$M!z&+1!z&CL!z&%S@2!z,<IQ@1!z,:!0$h%3!0$h$S@3!z051!z0/!}W%!z05!x\0K!x\lL!x\AL!x\2L!x\2L!x\2L!x\2L!x\AL!x\2N!s6,!#3`&N!#3`0>_!x\R!tu$N!x\+4Q?rf1!x\51ff3f1O2S@5!xe&M!s5%6!#3l=JQ@4!xe:K!xe&J!xe&7!xe+1!xe'4!xe/4!sS%!xe2!#3g@M!t2&L!t2&8!#3j6P!w-%!#3j;N!#3j=!z-+M!z-lN!z-AN!z-2N!z-2N!z-2N!z-2N!z-AN!z-2P!s6+:S!s?'!#3d&P!#3dX!vN$P!z-+9Q?rf3!z-86!yw%:!z-&P!s5%;!z->M!wU&N!wUlO!wUAO!wU2O!wU2O!wU2O!wU2O!wUAO!wU2Q!s6,!~]'Q!#Fa9Q!$?R&@!%,YR!{w$Q!wg+=!}w:!01C%3!01C$S@>!|k+4!}w'=!}w/=!sS%!}w3!xe57!xV%?!xe&Q!#@XAN!xb&O!xblP!xbAP!xb2P!xb2P!xb2P!xb2P!xbAP!xb2R!s6+=^!xS3R!}9YQ!sb%!xP'@!xP:O!xP&N!#B~05!xM'@!xM/!wR&!xM0!#7D@Q!t,&P!yW&A!#7D6T!v1%!#7D;R!#7D>!yn19!yn%B!yn&S!s5%C!yq>Q!yq&R!yqlS!yqAS!yq2S!yq2S!yq2S!yq2S!yqAS!yq2U!s6+>b!yq3U!yqY!wv$U!yq+D!yq:!06I%3!06I$S@E!xj+8!yt'D!yt/D!sS%!yt1!wq/R!wq&S!wqlT!wqAT!wq2T!wq2T!wq2T!wq2T!wqAT!wq2V!s6,!#8H&V!#8H9V!x$YU!sb%!x$'F!x$:S!x$&R!~s19!w}'F!w}/!sP&!w}-!~qAU!t'&T!y,&G!~q7X!v>%!~q<V!~q?!yF'T!yF&U!yFlV!yFAV!yF2V!yF2V!yF2V!yF2V!yFAV!yF2X!yF5X!#z3&@!#P73X!yIY!sb&!yI'I!yI:!0;N%3!0;N$S@J!xD+<!yL&!wR%V!wRlW!wRAW!wR2W!wR2W!wR2W!wR2W!wRAW!wR2Y!wR5Y!}r:Y!wOY!{y$Y!wO+K!}:/!u$$U!}:1!wh3W!wh&V!wh&L!wh+!#h3$JO1S@Mg04a[S@NQ@!#4-$Q>:g04b^S@!/o~$4c[S@P!uC$!uF'Z!#E\'Q!$Z}&oO2S@RO2!s6&?ZO2S@SO2O2O3Q>uQ!ss$!#zC'2S@T!u/+S@U!$9<'!u:%!tx3!yb+W!yblX!ybAX!yb2X!yb2X!yb2X!yb2X!ybAX!yb2Z!yb5Z!yb1@Q!ySRY!sk%!yS'VQ?N!yS+V!xW%?[!yS>X!yS&W!yS&W!wY+>Q@MQ!yF+WQ>:!xL&!y<%<LQ!xw$!xl0!x\,!#Bu$ef0O1Q@Ug04d8S@XQ16!s8$16f1O!+DX$CQ16f2O1f1!#]=$!$D|$Nf3f2O2!s/%!#]7%Y!sz%!sI,!+cC$!s/$0!tQ$!ss%3!2|?%!tR&S@ZQ@Y!sB&4O1!t$$!sB&g04dV!#q+%3f0n20!$7s&12!s-%0i2n2b!#9|$ni2o2b!+e8$o!s+$VS@[Q!uM4@!%=<$n!s+$o!s+$VS@\f0Q1!2qV$<Q2J!2;/$@]Q@M!$B#%2!1^k+>NQ1<Q@]!uU$!s1$MO2O3d!%=u%=S@^!#GA&!su,Q3F!s2%O2dO3Q@MO3S@_Q7BQ1=Q@MQ1=!xm5!0G7%3!0G7$S@`!xm+@f0!xl,Y!xl3!#3&']!#3&'a!x~9S@!25P$O3i2p1!&CW$pf1Q@]f0O6!t`5Y!t`&X!t`&c!t`+?Q@]!ta,X!ta<\!ta+d!za@g04e:S@e!#@a=[!t[&Z!t[&f!#@a6^!}9'!#@a9\!#@a+S@g!#@d-f@Q8!#5c'!wA-!t&,]p!#8j%!#6B&h!t,4!0KX,S@if@O3S@jQ@[Q!z02E!z0&kQ?m!z0'E!z03k!z0+?m!z02l!z01E!z0-E!z0%?mO3S@mg04eTS@n!z5$k!z58\f0!v}&!#E]-B!#3x/[!xO<!/|,&!z/;o!#42'012pQ@^Q@_Q!t^&]!t^8]Q@k!wq%!xV%p!tb+C!{m/\!ta<`!z2+q!td;r!td2lQ@m!}S&?m!td8^!vD%!0MV1D!{m0]!ta<a!vD@!t[0f3Q@k!}E-!uv/!t<$!u2'f0i2q4Hms!$Kc$q!y2%Q@Mf0!07p%=Q?m!s3-@heQ!,Qm'2SQ1mQ?OO1S@sO3S@t!#8P&=Q!2tk$aO2S@uQ2jO3S@v!sD3tO2S@wQ1mQ1FO1O3S@x!sI3kO2S@y!,RQ$@z!sD2!1s+$?Z!{o&{O2S@|!su$vQ@i!$F5%@}!s\,!2y`&!sD-~!sD-!2yZ5!sP%!,OC$A!2ug,!2y0&!sp,A1!sD-!2y,%!sD-2!sD-!2xN5!t6+SA3O3SA!,IF,2XQ!s:%5!uu23>O2SA6!,R@$A7!vY3yO2SA8!,Ty$A9!sb3:O2SA:Q!1}Y'SA;!sI3AO2SA<Q3CO3SA=!sA0DO2SA>Q3EO3SA?O2SA@O2SA!sX$BO2SACO2SA!sL$EO2SAFO2SAGO2SAHO2SAIO2SAJO2SAKO2SALO2g04f0SAM!ym,!#Dk'Z!#Dkk[!#Dk@[!#Dk1[!#Dk1[!#Dk1[!#Dk1[!#Dk@[!#Dk1]!#Dk4]!#Dk1a!#DkQ\!sk%!#Dk%ANg04fNSAOQ?WQ1uO2O2O1Q@sf<Q1uO1SAP!$4%%@sO2SAQO6Q@t!#?F&s!x\$CQ1=f0Q@s!#5>'AQQ1ffA!sv$f0O6SARi2r1!$V6$rQ8SQ@vQAL!sm&!#`l$Z!2Sc$!sw-2j!sw'SASp+02jQ@uf8Q2aQ4_Q4`Q?t!s2$pQ?sQ1u!s/&@{!s/&2p!s/'t!s/'3!sS'!2ZF'4O!2W]$!s?'z!sQ'0Q4NQ?s!$Hq4SAT!#z]$SAUO6!uB$xQAKQ!zV%!#4Y$7{QANQ!vr%2t!vr&!#4q%f<Q2tO1SAV!$7z+!,wh%AWO6Q@x!v5'!s>%!v0/!#5\'!w-'W!w-%2t!w-'X!w%-zQAJ!w%3k!w%2m!w%,Yp+02fQ@yf8Q2k!w%-kQ!ui,Z!ui&}QAI!ui'|!ui3@{!ui-!|5'O1SA[f<Q@{O1SA\!us&A[O2O6!#3>%@|QA[O3!uv-!sc$\O1!u}5!#AC,]!#AC,A]!#6K$!v?&!w$,vQ@g!sA$2!vQ%@{O2SA^!#:U'!vQ%~QAH!vQ2!3#g$!tK1n!ss'!t6&p+03DQ2Qf8Q1l!vX,1l!vX-_!vX%A0QAG!t13q!t15!#9X1g!#9X&!t?,@Q2Rf8Q1q!t?-q!t?-`!t?&1QAF!wq&2T!wq31z!z\41zO1SAaQ!zL$!#9U%T!z9,SAb!z_AMQ!wK<M!wK21zO2SAc!wK1A2QAE!u#'U!u#320!|]50O1SAd!u#0U!u#/e!u#@21!u#<21!u#220O2SAf!u#24QAD!|w37!xA7!#=c/!xA2SAgp+02oQ2Vf8Q27!}7-7!xD-h!xD&5QAC!tB3=O2Q!sl%nQ2Xf8Q2=!sl-=!sl-i!sl&7QAB!sl23>!u013@!tp,jp+02JQA6f8Q3>!t&,3>!t&-k!t&&9QAA!tp3y!#4,1}!t&,lp+02ZQA8f8Q2y!u--y!t&-m!t&&;QA@!u-3:!w84!#@D$!t/'np+02NQA:f8Q3:!u3-:!t/-o!t/&=QA?!t/3A!v72C!t&,pp+02FQA<f8Q3A!t&-A!t&-qO6!sy3D!sy2E!sy,rp+02EQA>f8Q3D!sy-D!sy-sO6O!&G6@@jeO4!#O7%!#I1%i2s4__r!$n0$!-3M$qi2t4Hinv!s4$t!%BQ$n211100001012!#Xq%!sF$=i2u4Hfr!#Xd$u!sTEv3H!3F^%v!sSC!s+$0!sL'0!sL-12S000i2w1e!u0$wi2x4Hsok!s4$xi2y3Hfb!s3$yi2z3Hv!s3%zi2{5Hpins!s5${i2|4Hsc!$yO$|i2}3Hs!v&%}i2~3Hw!+VX$~!#Z|$BQ6KO1Q1!-dh3CO!-bu,!sC'Mp!-e&&I!#C5%!sM$SO2!#pWB!1OA%3!1OA;!&Hr$!1OA<3!1OA;p!/+e$!u51D!u5/g04gS!tnAC!tn&B!tn<!sE%!tn=D!tn;f2!-Ib$i303HokpB013!,~j$!vt/B!vt/D!vt,7B!uN'!s@$E!s@&!s;$CQ1Df0Q:!#RS&Qg04h2!sP-3K!%IX2FO!#SH%!%IU-!-qy$!%IU'=<!%620!%I@P!-[%&Q!%I=-!1;}$!%I=4O!sS&!t?2!%I7-!%KB$!%I41!1<u+!%H40NO!%I43!%I15O!-t2A!,Q%/125!%V#~!%V#;dQ4eQ=!+Mh+!%6^95lf!%n@~!%n@F3!{%&CO1f0!#@2%D!s:,Q99O3!--j&!-,2&BQ<TO3SAtQ!-fm&Q72Q!-eF%!-fL-AuQ!-fL/QQ41Q6XQ77O1SAvO4SAw!sg/g04hUQ9GQ!sB%xQ7?O3SAyO3SAzO3SA{!-Cg+B!-ez4F!s0/f9!}5'!sB,!-eu0G!-Cp-!&_,~!&_,?!-Cm'!tb$[O!-`Y~!-`YA!s+$!-`M,FO!-_1$Q!-_s'!s8%!-CL%!,a'27VO2SA|O2!sC8\O2SA}O2Q7^Q:2QA|!s+$}Q7!sR$:2!-C2%:2O!-C2D!x\5Q!%bB%!s6'!-^[&Q!-Yh/!xL_7oQ7pQ7qQ!-XT[7tQ!-Tg,]!'#w$PO!&cC~!&cCE!s+$!-;SMC!#JN%7{Q=C!&/q$A~!-PG3!-;c8=C!-P6'!x?$!-;c0BQ<T!-P0/AtQAuQAzf3!-;[/<T!-P3'<T!-P3,B0!-;k1!sw$Au!sw1wQAy!#3L/!/B[,FO1Q:5f8!yd'V!s>-!-L]21!#:L$!s$$!vOHA~Q5Q!vD$4!v??Av!v?AAw!uF1x!-SI1<TQ9G!v<+!st%!sj4x!sj0!-SA1B!-SA;:!#6Q&!s@'!-R}'!|h_!-QPg!-Py789Q8=Q!-LC'!#8'~!#8'+8?Q8@Q8AQ!-K/18HQ8K!%Qp~!%QpG!s+$!~MVA~!-FzD=C!-Fz>!~=%;!z81!-Fz/?!~E4:O2Q!~597=O4eQ!-Fu$At!-Fu+O6O6!-EN+B!&e#%!-F#$A{O3O4SB1eQB1Q!-Fo1CQ=C!-Fo=Ax!s/'!#@@&AuQ!-Fn&O3O3SB2!-Fr0CQ=CQB2O4SB3eQB3Q!-Fm1E!#se$B4!-Fm7E!#sB$B5!#sB$B6!sG6pO2SB7!-Fm$B8!sG6tO2SB9!-Fm$B:!sG6yO2SB;!#pr$B<!sG530O2SB=!-Fm$B>!sG65O2SB?!-Fm$B@!sG6:O2SBAQ8cO3SBB!sG6>O2SBC!#rd$BD!sG51lO2SBE!zF$np!#=u%1O3SBF!sS6qO2SBGQ1!-E~6F!#]l&SBH!sa6uO2SBI!sa$v!t60J!sS6zO2SBK!#ap$!sS0L!w,6!vd$MQ!-E~'!sS+N!sS67O2SBO!#_|4!u8-SBPO3SBQ!sd6=O2SBRQ!sG%S!sG63O2SBTQ1mQ=<!tS%!&V?%BVO2SBWO2SBXO2SBYO2SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SB!{'$bO2SBcO2SBd!-El$UQ8SQB6QBdp+02Q!s4$8QBcp+02M!s4$:QBbp+02I!s4$<QBa!#\D$8SQB>QB`p+02A!s4$@QB_p+02=!s4$BQB^p+029!s4$DQB]p+025!s4$FQB\!#c0$8SQBHQB!0,_$!s4$JQB!0TC$!s4$LQBYp+02c!s4$NQBXp+02b!s4$QQBWp+02Z!s4$SQBVp+02Y!s4$U!-El%^!-ElQB!$\v&==Q!-B&4B5!wW$j!s<27!sZ-!-Ar3B9!sD-!-Aj3B;!sD-!-AU3B=!sD-!-AM3B?!sD-!-AE3BA!sD-!-A=3BC!sD-!-A53!}}%!sD&!-A,3!}n%!sD&!-@p3!}Q%!sD&!-@h3!}B%!sD&!-@`3!}3%!sD&!-@X3!||%!sD&!-@C$Be!sG0RQ!s72T!sX-!-@;OBfeQBfeQ9MQ==!}I%9RO3SBgeQB!zY$!-7%$!-6e$!-6I$!-5}7!/Yl$B!-5A$!s8'!-0|$BiO2SBj!sa$!-5H6!sa&!-5H,!sa,lO2SB!-5H6!s[&!-5H,!s[,oO2SB!-5H6!s[&!-5H,!s[$rO2SB!s'$s!s[0!#5t$!s[&tQ!,5y'GO!,5y%BuO2SBv!s[0!%LU'O2SBwQ!-5;'!tm,xO2SBy!v,$!-4f6!sa&zQ!-4f'!sa,{O2SB|!uP1Jp!%&D$O2SB}!#RD+IO!-4f%B~O2SC0!s[0?JO2SC1Q1aQ?JQ:7O2SC2O2SC!yk%_Q:PQ1aQ:OQ::O2SC4O2SC5Q:?O2SC6O2SC!sY$8O2SC9O2SC!sL$;O2SC<O2SC=O2SC>O2SC!sX$@O2SCAO2SCBO2SCC!-3u=!%3D&SCD!#b6/JO!&+e8!&,='CE!#`:0SC!/>~Q!$mC&SC!/>~0!1p4$!#bN4!&,='C!/>~2C!/>~0P!wb$C!/>~3!1q5+FQ!&e^/!sj$!/>o6S!&+V5C!/>o<SO!&+V4C!-xNZ:aQ!-,w6DO!&d5~!&d5LCDQ!x_JCGQCIQCJQCKQCLQ!v/]gQ!-%d&!-%S1D!-%S~!-%SOCCQ!-%S1!vF~!vF;!+#p&!&j^0B!yO~!yO~!yOgqQ!,{;9B!,{;~!,{;OCBQ!,{;1!yO~!yOC!,{;0C!yO~!yO~!yOguQ!,wm9C!,wm~!,wmOCAQ!,wm1!vF~!vF;!']A%!,up1>!yO~!yO~!yOgyQ!,rY6!v/~!v/I!yL%BjQC@!s/$hQBifw!vE~!vE@!+#@a!+Z|4;2f9Q;nO4f9Q;1O4SCN!+Hn92Q;]!,pg2SCO!%|<B!#~4C!,pe'd!,be+CP!&<9B!&<-\!t<&;!t<-QQ;:O7SCR!tDC!,%|f!,8s,!uRr[!+9t+SCSQ;CO7SCT!t^Dy!t^w!,jk$!,lD+CUQ;JO7SCV!xH~!xH$14!xH-WQ;MO7SCX!tD+!,iX,CY!s,%Z!+-G~!+-GL!,d8/^O!,d8%C[!,d8>!22E&SC\!+-k2\!#d1'!sK$!+-kK!tH$n!s^&ffflp+01Ip+01Qp!+-\%2Bp+02Cp+02D!#PL$!#6O$!#=q~!#=qFjQC?!s/$!,d8,!#DB~!#DBA!,d80@!#=q~!#=q~!#=qb!#:OS1DQ!,c9?;2f:Q;aO4SC]f:Q;^!+\B-yf:Q;`O!+\,E!#9[[CQ!,ag$C^!sgC!&A+E<:Q;w!,M2/HO2SC_!$:g'!t0^!,^;%!,?1&SC`!suC!+m,\!,a#aC_!+NMg!ug$!v[,!,`|J!#;lf!#:xD!#9|,!,`|~!,`|&!s+$!,=+MQ;lf0Q!#9f/cQ3`Q!#9Q8!$_s'!#j-%!s0$^!#9[O!#5s%ffflf|p+01Ap+01Ep!+A?&!#9\3!#5=$!#J%~!#J%FmQC>!s/$kQBlfo!#J%~!#J%~wQ1DQ!#Id-yf9Q;m!#68h!#GqD!~uI!#5q01PO2SCa!#5qI!#5DD!#4z:!,[zuCa!,[z0Cb!#4H1CYO8SCc!~i~!+M+S!~i0!+i}&!~lD!~bQt!#E?,!~c,!~^:!#E<~!#E<KBpQC!$&5$nQBofk!~^~!~^t!#Ud<!#B$$u!+wD4!#UZ/:Q;0O4f2!#UZ+f:Q;v!#3:i^!}fZ!}/@!,YP-38O2SC!,{p&!}gB!#?1$!#3s&!#Bha!,YP%w!,YP'!#4t~!#4t%!,YMX!#4G3!tDQCS!+fx0!u&RB!,YJ^CU!,YJ^CWQ!,Y/~!,Y/mQ;{!#7DP!$'d$!#C2_v!#7N-t!#7P$!#C0=!#6H$!#7P~!#7PFsQC<!s/$qQBr!#lY~!#lYG!$1G'!2eI13!2eI%!sD,fk!#lu~!#lu~!#luc;|Q!,RH3!2i$%!v<+j!#m&~!#m&MvQC;!s/$tQBu!yu~!yuIC\!ye,fl!yW~!yW~!yWf<0Q!,Oo3!yW%!v<~!v<S!yW&yQC:!s/$wQBx!#Dv~!#DvPQ!#Dj:!,OTM4Q<4O4f8Q<5!s,%3!#`30!,NQ-Ce!#`;~QQ<8O7SCf!#E4v;8Q!,M~S;9!#B:]!,MQE!,+`[CU!,+`^CW!,M5~!,M5RQ<@!#AZ1!,I{'!#A4-O2!#R/C!#AVG!t$+!#AV$!#Q~'!#AO3!#3C$!#lr~!#lr~!#lrp!#3t^;2!#3b><A!#QIi!-$b[!,IvG!#Pl6!#[I&!|;~!|;4!s+$!,}+&B012iQ<B!#K%:1`!|'-!{^+!|W=!#K-O!|V5!#K#9!{`%!#yg~!#ygF}QC9Q!,FF1!#yg~!#ygA!,FF0A!#yg~!#yg~!#yg~!#yg4!#3mD!#@h06Q;0O4!#4#-!#@Nh!#3r^!s@;!-XBX!,E`$!-XB,>!#[Yc?!#[Y_@!#[Y_C!#@a_!,E]~!,E]TQ<F!#7>2^Q3Z!#6z:!$1kO!#3B&!$1j%2!#@O~!#@O[!#MP%|QC8!s/$zQB{f{!#w&~!#w&}!$A4D!#vhf!-R|,!$:I~!$:IN!#sd3!$:7&!{-:n!{8Z9!#?4,!$9}'Mp!$9}~!$9}dC0QC7!{C$}QB~!#c=~!#c=KJ!vp'!,Aj,^!%+p$Q!#\X~!#\X~!#\XdGQ!,?f3^!#c1$!v?~!v?U!yl&3QC6!s/$1QC2!yl~!ylMV!}a-!$m|$g!%R%$CgfN!ym~!ym~!ymgJQ!,<W,Cg!v-~!v-O!y\&5!,<W%:PQC4!y\~!y\PW!#4M'[O2SCh!%Yi$ChfO!y\~!y\~!y\gMQ!,9H,Ch!v-~!v-OO!,9H<!vB~!vB;OQ!,8$0f!%O@~!%O@F!v%~!v%BQQ!,6`0^!v%~!v%H!,6`UQ!,6['F!&17%?K!&-&$?L!&,v$Ci!,3Q$Cj!%#|$Cj!,-F9Ci!,3Q$Ck!sO&k!sO>sO2SCl!sO&l!sO>tO2SCm!sO&m!,3Q9Ci!,3Q$Cn!sO&n!,/i9Ci!,3Q$Co!sO&o!tI>wO2SCp!sO&p!sx>xO2SCq!sO&q!sO>yO2SCr!sO&rQ!,3Q8Ci!,3Q$Cs!sO&s!,3Q9Ci!,3Q$Ct!sO&t!tI>|O2SCu!sO&u!ul>}O2SC!,\3$QCv!sx>~O2SC!1lo%Cw!,3Q9Ci!,3Q$Cx!sO&x!,3Q9Ci!,3Q$Cy!sO&y!,3Q9Ci!,3Q$Cz!sO&z!,3QOC{eQC{eQ<gQCiQ<!v^$|eQC!,,j9Jp+03K!,,j&C!,,j%C}!+}h%SC~pB!,,b<!sd&!,,b-D0!si%D0!,,b&D1!si%SD2!sl@!,,b%D3!sg&3!,,b&D4!sg'5!%Fb$D6O2Q1DQ!,,]1JO!,+M&C~!,,%,D2QD6!sU$!,,X0K!sU+D1!sU/5!,,X$Q!,,S1!sU-4!,,SAQ=;Q@0!,%]&D7!uG&7!,%]B@0!,%]/D8!s_&8!,%]B@0!,%]&D9!sZ&9!,%]9D:eQD:eQ=BQ?pQ=DO2SD;eQD;Q8S!+zV+GQ@0Q=JO4SD<Q!+zo-!s?%NO4SD=!s?6QO4SD>!s?6TO4SD?!x,&@O2SDA!%:l$=XQ!+z^'!'qF~!'qF8=fQ!+tS6!%7D~!%7DN!v/_!u{/!v;/!v/BhQ!+q{9D!+q{~!+q{X@0!%i0$DB!+q{0DB!+q{/Q=k!zB$!+qv+Q=m!'pZ+!z_%!+qK%!s1%!'pL3D<e!~z$=QDA!zt$qQ!+q#'!zt~!zt;vQ!+n_0hO2SD!w;%!we~!weASDD!zt~!ztB}Q!+lE0`O2SD!uQ%!zn~!znV7:O2SDF!+E`$DGO2SDH!zt'F!+lE,DI!zw-!+lE,!+l7-!zw$!+l%&!s1%!zw5=!zw%>QD@Q8SQ!+kn$!+CR4GQ!+kV/DJ!+@x'!x<~!x<:>>Q!+h10`fhO3SD!w<%!#7:~!#7:@!+h1$DJ!v7f!+e]f!+;X+G!+eX%!}8~!}8C>EQ>FQ!}%~!}%HQ7XQ>HQ>IQ!+b;'!wl`L!taeO4SDLQ1=Q>RfEf1Q!+ZS7O!#]>&DM!#37&!s>'!%Tl-@!&7|1SDN!uPH!%TZ'V!#e+&DO!t6'!s>'!%TZ-@!%TH2DP!%TH/!3lS$DQ!%TH2VO!&7y8WO!&7y3SDR!%TW5X!%TW5DS!%TW;X!%TW5DTQ!+S@f!s+$!+1z>!#7]-5aO2SDU!+S3?GQ1mQDGO1Q!+Rv:!#?n$!+Rv,!+Rh-!#8:$r!#8:+!+RZ5D>!#8:$?!#_0%!+RG$!+3`4GQ!+R4/DV!#8:~!#8:BxQ>yQ!#8%~!#8%KtQDV!#3;f!+L[oG!+L[/!#EA~!#EA8>{Q>}Q!#E2~!#E2F!z]~!z]A?0Q?1!#:u~!#:uH!#98$?3fEf1Q!+EX-DMQ!#8RIDOQDPQDQQDRQDSQDTQ!+@y~!+@y1DUO2QDI!#5r%t!#5r8UO1Q!+@i:!#5r$!+@i,!+@[-!'mN$=!#5r'!+@M6D?!+@M-Q!+@H'!sb%@O4SDWeQDWQ!+?\+Q!+?8-7<!s/,?DO3O3SDXQ4!+>m,!+>{2AvO1Q?H!sQ%Y!+>n/IQ4!&rdc!'yP,!&rd6!sE-v!s62M!s61!#<9$!s6,!$GU$!sF-!&rd6!su-Jp!'g:0!#}X&L!&rd0CE!+>kFDZ!+>k+!tV$LO2!+>h/HQ2GQ?MQ!+>[9!+>$4!+=x'!+=p'!+=h'!+=`'!+=XgAvQ!+:eAD[Q?[Q?\Q?]Q?_Q!+,A'?cQ!++KI5QO4!&>v$AvO4Q?e!t$$9SD\QB2Q4_Q!++%3!s@$O4SD]O!++%%Q!+'|1DXQDYQ!+'w,Q!+'r$DZ!+'r4D]!+'r%!+'_<Q?oQ@1Q?qQD\O1SD^!'q],!~U%?tf0Q?uQ?vQD!,90$7<O3SD_Q!'qcBD\!'IA'!'qI9z!tD&`O!'qQ2}!s@&aO!'xc6!'~L4@4Q!u20D!%~s&?xQ!'mvD!tx/7!tx54Q!tp-!'m\%!th:!&^2@L!{}&K!&^2;O!sE$!&^2<M!&^2;!'zM,@9!v'=!&3Y$O!'d@AL!sj$!v4-8!v459!v4/!'sq$!v45!t`'=QD^!'rr,!t`+@5Q!'kUA@=!tW0!'gJ+!'rC'=!tW/!'gJ%!tW2!w]AP!w]&O!w]<!'n5$!w]=Q!w]>!'r@'P!',&k!'l3,!#9D6!sE-v!s62M!s61!#9D$!s6,!#9D$!sF-!#9D6!su-Jp!'aJ/C!'Um3!6n9&!',&QR!sb%!',&$QD^!'r=,!yQ,:Q!'eQ?P!w=&Q!w=lR!w=AR!w=2R!w=2R!w=2R!w=2R!w=AR!w=2!'`n,!#=[&T!'Uj9T!wLY!'ee$!'1P&Db!}?0!'k2+!&;k&Db!}?-Db!wJ%!}?3!x33!'qZ&T!#4@AQQ@D!tN0!'fn+!'md'D!~g/!'fn%!tN0!~eAT!~e&S!~e<!{9&!~e<U!~e?!ul/!'mX&V!ulBTQ@I!ul0!'cU+!'i\'I!ul/I!s\%!ul1!sx/UQ@K!sx0!'_1+!'eW'K!sx/!'[C%!sx-!vd6!'T`,!vM-[!vR$!vM=Y!vM?!u#'W!}}&X!}}lY!}}AY!}}2Y!}}2Y!}}2Y!}}2Y!}}AY!}}2!'<P+<!#K/&<L!}_RZ!so%!#6,&!xL-!'Qo+!'dW0Y!vllZ!vlAZ!vl2Z!vl2Z!vl2Z!vl2Z!vlAZ!vl2\!s6,!#5k&\!'@-1d!v{R!{+$\!#5\'c!#5;-cp!zX$!|'0!w?%!'SO+=Q@MQ!'V~'SDd!'b_2!sQ/!wj%AN!'_$,A!u<$Y!'_$5!'U`,!'^f0Z!'NN2Ch!'^fKDd!'Qb%!',0$!'ZQ9]!#6&%!'Qb%De!tX+@f0Q!'Pu1!'Y_=\!sn&!'T31!'Y\$!'SI&Q!'Xm?!4x0%3!4x0;3ap!'E8%!#469!4x0,SDf!'Xj:!uZ/!t&,`!y4'!xM'g!t,4^!t,/hf@O3SDi!'T%%!'WG?_!'T%$!6sB1!'WG0^!'T%;!4FG&!'T%E!'WDF`!'WD%_!x`&j!t_+!'WD/_!t^<c!t^@SDk!ta2!'WADa!v>%`!v>1!'WA0`!t^<dO!'WA[!us/Q@]Q!u2+!&~X%!'W9DDgeQ8SQ!'V{$!'Vc$!'VF$!'V--!'Un'Dh!&\j%D!1|l,!'Un'!sD,m!sD-!'Un6!sP$!&_3$D!1}1,!'Un'!sp,o!sD-!'Un&!sD,!1}@,!'Un7!t6'SDqO3SDr!sU-XQ!s:%sQACO2SDtO2SDuO2SDvO2SDwO2SDxO2SDyO2SDzO2SD{O2SD|O2Q!'Sp7]!#:hk^!#:h@^!#:h1^!#:h1^!#:h1^!#:h1^!#:h@^!#:h1`!#:h4`!#:h1q!#:hQ_!sk%!#:h&}QAOQD[!'Sk-QAPQ!'SY&A!#gU$!'R|&D|!'>j/]!'R|$!'Rf$mQ@uQ!'Q4,D{!'Q42!t;+!'Q42QAVQ!'Pu&!'P;1Dz!t@3kO2Q!'O}$iQ@yQ!'Oc&DlQDy!'Oc2!t@+!'Oc4^O1O1SD~Q!'O\'D~!'O\0D~!'O\4_O!'O\@`!#85,E0!'K79vQDf!'I6%!'OR2DmQDx!uh2!'OR8!si&!t+&p+03GQ2QQ!'O8&DnQDw!so3!'O8C!s{$2!s}1CQ2RQ!'Nv&DoQDv!'Nv2!y[,!'Nv1Q!'No&!'N\D!vK<M!vK-!'NR1DpQDu!'NR2!y{,!'NR1Q!'NK&!'N8D!t[;21!t[-!'N-1DrQDt!zj3!'N-C!w73SE1p+032Q2VQ!'Ml&Ds!'Ml2]!'Ml$!sR%1Q2XQ!'MR<]!'MR$!'M<$MQA6Q!'Lz<]!'Lz$!'Ld$]QA8Q!'LJ<]!'LJ$!'L/$QQA:Q!'Km<]!'Km$!'KW$IQA<Q!'K=3]!'K=$!'K#$HQA>Q!'JeEDi!'Je3!s+$!'J]%!s+$t!'IRGu!sLH!'JFc!tl$w!s+$x!s+$!,I>$!$#e${!s+$|!s+$}i314Hck'pB2131p!'ET'!'~W'102!t,$!s'$!tF$~f0O1i321s!sK$132!sK%12w1112Vi332s!tQ$33i346Hckr1!{$$34i354Hflr!s4$5i364C32b!s4$6i374C16!s4%7i383C48!s3$8i393C32!s3$9i3:3C!sw&:i3;2_H!u-$;i3<5Hhmap!s5$<!v=7!vc/i3=5Hhoff!sU$=!sUE>4Hh8!s4$3>!sTE?4Hhal!sT$?!sTE@3Hh!t%%@!sS=i3A3HH!wr%A!#\N?2b!#Ko$2a!#Ko:2e!sE$!#Ko;2c!#Y#:ei3B7Rhold6!{y$3Bi3C5!s7$!u7$Ci3D5Rbit!|,$3D!uF+0!us;E5Rout!w}%E!sUEF4!sU$B013F!vxEG3Rin!sS$G!sSEH3Rp!wz%H!sSEI4Rl!#Sf$3I!sTEJ4Rpt!sT%J!sTEK3Rnh!sS$K!sSEL4Rhv!t%%L!sTEM4Rnx!sT%M!sT?2!sT$N6Mmap_W!xX$Ni3O!s6%P!s6$Oi3P!s6%S!s6$Pi3Q!s6%Z!s6$Qi3R!s6%f!s6$Ri3S5Moutc!s5$Si3T3Mf!~l%Ti3U3Mzs!s3$Ui3V4M!xT$213Vi3W4Minp!s4$Wi3X4Mwin!s4$Xi3Y6Mcode!s`%Yi3Z5Mwork!s5$Zi3[5Mle!'XN$3[i3\3M!'X@$3\i3]4Mrod!s4$]i3^3CS!#4,$^i3_5Csp47!s5$_i3`3CP!u{%`i3a3CI!s3%ai3b3CI!v,%bi3c3CS!s@%ci3d3CS!s@%di3e3CSI!s3$ei3f3CZ!sM%fi3g3CZO!s3$gi3h3CZ!sM%hi3i3CZ!vx%ii3j3Cf!sZ%ji3k3Cf!t%%ki3l3Cf!sZ%li3m3Cf!sZ%mi3n3Cf!wQ%ni3o3Co!sg%oi3p3Co!sg%pi3q3Co!sg%qi3r3Co!sg%ri3s3Co!sg%si3t7Cnofas!w\%ti3u6Chook!vz%ui3v5CTOT!#8J$vi3w6Cflush!s6$wi3x3CWB!s3$xi3y3CP!sP%yi3z3CI!s3%zi3{2C!tN%{i3|3CZ!tu%|i3}3Cs!xr%}i3~4Cre!tX%~i402G4pB0140i412G3!s2$1!#3RC423G19!sS$2!sS'!'`X;433G2!t4%3!|uD443G2!t$%4!sSE53G!#<l$45!tUE63G2!sS%6!sSE73G1!sS%7!tUE83G!0v+$48!sSE93G25!sS$9!sSE:2G2!sR$:!#3yC4;3G!%=f$4;i4<3G!%=y$4<!x<E=3G1!t5%=!v8E>3G!%?%$4>i4?3G2!s`%?!t5E@2G!vq%@!uoEA3G18!sS$A!sSEB2G!yI%B!sRC!uUEC2HF!sr$C!w8ED4Hckr!sT$Di4E3Hw!s3%Ei4F2RI!s2$Fi4G2HJ!s2$Gi4H2HM!s2$!#B[$0i4I2H!s2$4Ii4J3Hhd!s3$Ji4K1g!s1$Ki4L2hb!s2$Li4M1!sg%!s+$2mi4N2!'js$4Ni4O1c!s1$O!t+$2o").
Qed.

  (** FHCRC clear: + 0x1350 .. `j + 0x13c4` .. the crc32 call, the header stores on the way *)
  Lemma hcrc_skip_call_h : forall s c r R M hb g,
    cv_hd v <> 0 -> hrep6 M (cv_hd v) hb g -> Z.land (is_flags s mod 2 ^ 32) 512 = 0 ->
    LMEM v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 AddrP.f_crc32) (hcrc_mem s M) s6p_rom)
      /\ HCALL v r R1.
  Proof using C.
    intros s c r R M hb g Hhd HH Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fix HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof HH as HH'. destruct HH' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    pose proof (is6p_flags_h _ _ _ _ Msc) as C24. pose proof (is6p_head_h _ _ _ _ Msc) as C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    arm_symex_open (ilSx [AddrP.f_crc32] []) 24%nat [false; false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 32); (46%nat, 2 ^ 63)] v r [is_flags s mod 2 ^ 32; cv_hd v] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348))) M s6p_rom) R1 HR1 Hfr Hms.
    5: ob_sok. 4: ob_fbq. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HSKh LEFT" G end.
    exists R1. split; [unfold hcrc_mem; by_run Hms|]. hcall_close HR1 Hfr.
  Qed.
  (** the two stores keep LMEM / RETC and leave the header at hcrc_g *)
  Lemma hcrc_mem_facts : forall s c r M hb g, hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s c r) (hcrc_mem s M) /\ RETC v (mkW s c r) (hcrc_mem s M)
    /\ hrep6 (hcrc_mem s M) (cv_hd v) hb (hcrc_g s g)
    /\ (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> hcrc_mem s M x = M x)
    /\ (forall x, M x <> None -> hcrc_mem s M x <> None).
  Proof using C.
    intros s c r M hb g HC HR HM HRC Hput.
    pose proof HR as HR'. destruct HR' as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _).
    assert (Hag : agree_out [(cv_hd v + 68, 8)] M (hcrc_mem s M)).
    { unfold hcrc_mem. apply agree_out_wbytes; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; cbn; lia |] | lia
        | rewrite length_Z_to_le_bytes; cbn; lia |];
        intros a Ha; rewrite ?length_Z_to_le_bytes in Ha; cbn in Ha |- *; lia. }
    assert (Hg : forall a, M a <> None -> hcrc_mem s M a <> None) by (intros a Ha; unfold hcrc_mem; apply wbytes_grows, wbytes_grows, Ha).
    assert (Hfar : far6 v [(cv_hd v + 68, 8)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. left. lia.
      - intros x Hx. cbn in Hx. unfold offimg in *. lia. }
    split; [exact (LMEM_agree_far v C _ s c r M _ HM Hput Hfar Hag Hg)|].
    split; [exact (RETC_agree_far v C _ _ M _ HRC Hfar Hag)|].
    split.
    { unfold hcrc_mem. rewrite bit9. apply hrep6_st_hcrc_done; [exact HR | | lia | exact (hctx6_bufsep v hb g HC)].
      change 1 with (Z.ones 1). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (is_flags s) 9) (2 ^ 1)). lia. }
    split; [| exact Hg].
    intros x Hx. apply Hag. intros Hin. apply Hx. cbn in Hin. left. lia.
  Qed.
End HcrcH.

Section ArmHCRCh.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6pj ROM.

  Lemma hctx6_hcrc : forall v hb g s, hctx6 v hb g -> hctx6 v hb (hcrc_g s g).
  Proof using. intros v hb g s H. apply (hctx6_same v hb g); try reflexivity; exact H. Qed.
  Lemma is_head_ic : forall s v m, is_head s = 0 -> is_head (iset_mode (iset_check s v) m) = 0.
  Proof using. intros [] v m H; exact H. Qed.
  Lemma is_head_m : forall s m, is_head s = 0 -> is_head (iset_mode s m) = 0.
  Proof using. intros [] m H; exact H. Qed.

  (** HCRC's code from its entry, with a gz_header *)
  Lemma hcrc_core_h : forall v s c r R M hb g, ictx v ->
    is_mode s = HCRC -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g -> is_head s = 0 ->
    0 <= is_check s < 2 ^ 64 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1348))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ harm_post v (mkW s c r) hb g M (harm_HCRC (mkW (iset_head s (cv_hd v)) c r, g)) R' M' pc'.
  Proof using CRCN ROMok.
    intros v s c r R M hb g C Hmode Hhd HC HR Hh0 Hckr HM HRC HX HF HV RI CI.
    pose proof HX as HX0. open_lx HX0.
    assert (Hwr : 0 <= is_wrap s < 8) by (clear - Xwrap_rng; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof RI as RI0. open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by lia.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [Hf0 | Hf1].
    - (* FHCRC clear *)
      rewrite (harm_HCRC_skip_h s c r g (cv_hd v) Hhd Hf0).
      destruct (hcrc_skip_call_h v C s c r R M hb g Hhd HR ltac:(rewrite land512_mod32; exact Hf0) HM HF HV RI) as (R1 & Hms1 & HC1).
      destruct (hcrc_mem_facts v C s c r M hb g HC HR HM HRC Hput) as (HM1 & HRC1 & HR1 & E1 & G1).
      destruct (hcrc_tail v C ROM ROMok CRCN s c r R1 _ Hmode HM1 HRC1 HX RI HC1) as (R' & M' & pc' & Hms2 & HP2).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      exact (harm_post_of v hb g (hcrc_g s g) (mkW s c r)
               (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)) M _ R' M' pc'
               (hctx6_hcrc v hb g s HC)
               (is_head_ic s _ _ Hh0) ltac:(cbn; lia) ltac:(cbn; lia) E1 G1 HR1 HP2 (NOCLR_refl g)).   (* F3 *)
    - pose proof (hcrc_need v C s c r R M ltac:(rewrite land512_mod32; exact Hf1) HM HRC HF HV RI CI) as HN.
      destruct (NEEDBITS 16 (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct HN].
      + destruct HN as (r1 & R1 & -> & Hms1 & HJ1 & RI1 & S5 & Hb16).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        assert (HM1 : LMEM v (mkW s c r1) M) by (apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]).
        assert (HRC1 : RETC v (mkW s c r1) M) by (eapply RETC_regs; [exact HRC | exact Q5]).
        assert (HX1 : LX v (mkW s c r1)).
        { apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]. }
        assert (Hput1 : 0 <= ir_put r1 <= cv_NO v) by (rewrite Q1; exact Hput).
        destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [W0 | W1];
          [| destruct (Z.eq_dec (ir_hold r1) (Z.land (is_check s) 65535)) as [K0 | K1]].
        1, 2: assert (Hok : Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) by (first [left; exact W0 | right; exact K0]).
        1, 2: rewrite (harm_HCRC_ok_h s c r g (cv_hd v) Hhd r1 Hf1 EN Hok);
              destruct (hcrc_B1_h v C s c r1 R1 M hb g Hhd HR Hok HM1 HJ1 RI1 Hwr Hckr) as (R2 & Hms2 & HC2);
              set (r2 := irset_bits (irset_hold r1 0) 0) in *;
              assert (RI2 : RINV (cv_NI v) (cv_NO v) r2) by
                (clear - RI1; destruct RI1 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11); destruct r1; cbn in *;
                 unfold RINV; cbn; repeat split; lia);
              assert (HM2 : LMEM v (mkW s c r2) M) by (apply (LMEM_regs v s c r1 c r2 M HM1); reflexivity);
              assert (HRC2 : RETC v (mkW s c r2) M) by (eapply RETC_regs; [exact HRC1 | reflexivity]);
              assert (HX2 : LX v (mkW s c r2)) by
                (apply (LX_step0 v s c r1 s c r2 HX1 NH NB); try reflexivity;
                 first [exact Xlive | (unfold r2; cbn [ir_ret irset_bits irset_hold]; rewrite Q5; exact Xret) | exact Xmsg | bk_side]);
              destruct (hcrc_mem_facts v C s c r2 M hb g HC HR HM2 HRC2 ltac:(subst r2; destruct r1; cbn in *; lia))
                as (HM3 & HRC3 & HR3 & E3 & G3);
              destruct (hcrc_tail v C ROM ROMok CRCN s c r2 R2 _ Hmode HM3 HRC3 HX2 RI2 HC2) as (R' & M' & pc' & Hms3 & HP3);
              exists R', M', pc'; split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|];
              apply (harm_post_of v hb g (hcrc_g s g) (mkW s c r)
                       (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r2)) M _ R' M' pc'
                       (hctx6_hcrc v hb g s HC)
                       (is_head_ic s _ _ Hh0) ltac:(cbn; lia) ltac:(subst r2; destruct r1; cbn in *; lia) E3 G3 HR3);
              [apply (arm_post_rebase v s c r c r2); [subst r2; destruct r1; cbn in *; congruence | exact HP3]
              | exact (NOCLR_refl g)].   (* F3 *)
        * rewrite (harm_HCRC_bad_h s c r g (cv_hd v) r1 Hf1 EN W1 K1).
          destruct (hcrc_bad_ok v C s c r1 R1 M Hmode W1 K1 HM1 HRC1 HX1 HJ1 RI1 Hwr Hckr) as (R' & M' & pc' & Hms2 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
          apply (harm_post_of0 v hb g (mkW s c r) (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1))
                   M R' M' pc' HC (is_head_m s _ Hh0) ltac:(cbn; lia) ltac:(cbn; lia) HR).
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct HN as (r1 & R1 & -> & Hms1 & HL1 & RI1 & S5).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (harm_HCRC_leave_h s c r g (cv_hd v) _ Hf1 EN).
        exists R1, M, pc6p_leave. split; [exact Hms1|].
        apply (harm_post_of0 v hb g (mkW s c r) (ALeave (mkW s c r1)) M R1 M pc6p_leave HC Hh0 ltac:(cbn; lia)
                 ltac:(cbn; rewrite Q1; lia) HR).
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [apply (LMEM_regs v s c r c r1 M HM); first [exact Q1 | exact Q4 | exact Q2 | reflexivity]|].
        split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.

  Lemma dispatch_h_HCRC : forall v s c r g, is_mode s = HCRC ->
    dispatch_h ivar_16 (cv_flush v) (whd (mkW s c r) (cv_hd v), g) = harm_HCRC (mkW (iset_head s (cv_hd v)) c r, g).
  Proof using.
    intros v s c r g Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
    replace (is_mode (iset_head s (cv_hd v))) with HCRC by (destruct s; cbn in *; symmetry; exact Hm).
    reflexivity.
  Qed.

  Theorem harm_HCRC_sim : harm_stmt HCRC.
  Proof using CRCN ROMok.
    intros v w R M hb g C Hhd HC Hmode HE HP HR. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_h_HCRC by exact Hmode.
    change (arm6p_pc HCRC) with (addr! (AddrP.f_inflate + 0x1348)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    open_pinv HP.
    exact (hcrc_core_h v s c r R M hb g C Hmode Hhd HC HR (hc_sr_head s SR) (hc_sr_check s SR) HM HRC HX
             HF HV RI CI).
  Qed.
End ArmHCRCh.
End FXG.
