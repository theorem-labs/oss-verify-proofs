(*        (E12,           ): HCRC's body after its NEEDBITS(16) (+ 0x1a20), and its skip path (FHCRC clear, + 0x19ac).
   Machine (inflate + 0x1a20): `lbu a3, wrap; and a3, 4; beqz` (no check: + 0x1a34), `lhu a3, check; bne s6, a3` (mismatch:
   + 0x1aa8), INITBITS, s9 / s8 := a5 / a2, + 0x1a44: `ld a0, head; beqz` (head is NULL in every state SRNGq admits),
   a0 = a1 = a2 = 0, `jal crc32`, then + 0x1a78: ra := 80(sp) (16209), mode := ra - 18 (TYPE), check := 0,
   strm->adler := 0, a3 := s0, a1 := flush, `j + 0x170` (the dispatcher). Mismatch (+ 0x1aa8): strm->msg, mode := ra (BAD),
   s9 / s8 / s2 := a5 / a2 / a4 (no INITBITS), a1 := flush, `j + 0x170`. Skip: + 0x19ac `lwu a1, flags; and a2, a1, 512;
   beqz` straight to + 0x1a44, the registers untouched.
   hcrc_tail walks from the crc32 call to TYPE's code; hcrc_B_ok / hcrc_bad_ok / hcrc_skip_call feed it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflA_Check1 InflGzHcrc1 Callee6c.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflGzHcrc2 () := KReplay.lz_vm "#%p,I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH45Logic2eq!s@/!ub4Z00C!wTr7is_mode!s~s4HCRCC!u[73notC56Stdlib6ZArith6BinInt1Z4land!uZwwr!y\@Z!xj?1Z01!tbur_hol!ubt8is_check!}mV4D17b3J6U8InflCtx64LMEM00K!tsr2iw!vpX!to6RETC!sph2LX!sn_;InflGzHcrc14HCJE!{I<6modulo!xgwflags!tG<3pow!tDf:!tD&Inv4RINV!wDh5cv_NI!sqmO!#6^73and00!v?<2le!sB>t!tl_!wq$A_Check15LFIXaC8!wQUPropExec4getrK!#9~C!#;;,!u|-4True01C9!tNT2E1:SymEx2Expr2zw!z&=add!x<lP!#;<s6ir_put!tplI!#=-ur_next!#9nwave!s~wbits!#@f9x00I!{VU6CatSim6msteps!#A3W!wv%D6U6Segs6u8s6u_segs!}5`mkstC!}5@7Z_to_bv!u%f7s6u_rom!zlh8arm_post!#=jr4ares01!#Fx;4unit00K!sFA!#BFs9iset!#F`w3BAD!t|uc!t}$sg!t$f6ZIfaceGMSG_header_crc_mismatch!#7b<sub!#5pksp!sqh4cv_S!tclZP!sqlR0!sqh6ic_ret!#4CU5Hoare6ret_ok!#4B@4BvWf!upiic!xHk8IMG6_TO!wYi9INF_FRAME!suh;INF_SCRATCH!vWl!z<j4ic!{ykic!#@PX!sq9P!sqmWB!}_l!sqoN!#@t8or0!uqi8ic_flush!sticv!stn7ic_TOT!u_i7cv!ssm8ic_hooks!xWlfa!sqm!#6wh6cv_opq!srh9ic_nofastI!#P5<!#:}lo_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZ!#V:X6SymAux3sep!t\oS!ssoI!ssoP!sso!x0oZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbel!#jxW!su56lm_ro!#dhdRod6:rod6_clear!tjh5lm_sc!sq_3IS6;is6_scalarsK!#9<T3J6S8ISLayout7is_ptrs!#[|zhea!#wFs3w_!#Evlh!#k&h7lm_lens!#=lYMemRel5cells!#`m;3nat!#|R-!sE7!x5g!#^3%7arr_ge!#j]us!vI%!w>kwork!tsw!s~Z!ts58lm_codes!tts8is!t#\!#688win!~gv_wind!#8-i5lm_!tsu8ic_in!#t~X!#4[Bc!wdlo!tnxr!x`uc_outbuf!x`lz!{Ii4izs6!tclf!#>Th7iframe6!#5gkoutc!#:#_4cell!y+s6ir!{#Z!#6P8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpWC4!#wJ%5Lists4List2In!#|S<prod!#|S>!sF$!$<%h;saved_slots!#s~@;bv_unsigned!#yl<op!$B?@3!|=s8is_wbit!#@hs4HE!#~YW!w&59live!$$Lw5ir!#?pu6ir_r!#HDt6ic!$%Ji!s}0;is_havedic!$7qibk_o!#IEwbac!s~t5FLAGS!$Mz78eq_ind_r!#3P<list01I!#4O&9micromega:ZM!s1';!~B%!tz$!$R3=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!uN<8B!t<&C!x?@CZ!sT$Checker_sound!$DR72eq!$7r>bool!#:E>!sF$1!tZA=!tZ0C!y5<4fi!ts4!z:32K!{-M2!w2D5Psatz06!sOK4!xO>3Pol!xMF!sp&!u>O1!|~@2!{&F8!zWE2!zWI1!wf<!$^/&2!#>w;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!sIE3!#7L76!#7L$!#}T75False!$aD>!$bp+0!t+89!sh$_in!#I4_4IS6h:is6_wrap_h!srd;is6!$]8$_hC<!ss]!$Yg,23FXG8HcrcBody:cell_lo1_4!t-~lo2_8!{:=mod!zD$bound!#5259SatDivModCZ_mod!zI&!s,&!#6w;:comparison!$Wn=7!sL%!$Ws<4one!$[n<9land_one!#g4,!#L-$7ListDef6Forall02I!$#-[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!wA;3app!t/c6NoVal!#\<_!zU$ArmLib64famA!ukdF0'K!x5i5K!$\Ab4e!#9k$!t^i1!#@/A2K!$t1?5Instr;branch_!sx&!uXi6!snj1!u8T!vzk3!sn`6region!$bcZ!#]3%<cell_read_a!$sY<3mul!$kS<of_n!sc>9mod_small!#7k5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Om8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;%;3nat00!$`+^3rdn!$iSded!#FRC1!%$Q:?!s<26BvBase=bytes_le_to_Z!#DdD4!#I:E6!sJF3!#=^B1!#<n_9scs!#<oh=!t^%_o!|U$!#QO73a!#7,m3!u#c7pins_okI!t^i0!zuevv!uJc8vb_goals!sodf!soj7rg!so$I!#9if!#EB`7fla!$_O$!#4m:snd!t0`6sok!t/@fst!#3~J>Riscv!sE+8store_ok!wWc>symex_!su'!#Qw2Peano2le!#Ki44Znat5Nat2Z6inj_le!#8{A7!#<E%!#=W<to_na!#4$c8!yy&!zjd;!v9&ou!#S~`!#I^-3ilS!tfc4RVal!#C:_9sym!%>j%1!}@asentry00K!slg!tZa!uK-!~wa3run!yRd!uH$!t]%!~^<6length!#4t`regs!~f\!wG+_reg!|?d6reg_i!vZd7changed!sndsr_pi!$AB[!sn%5sr_i!#8Uainv!whc4s_pc!sh`9mem!#Ca^!v-+_log!#IJU7CatExec6wbytes!#H>RZ_to_le_!sc$!%G>=N00!$%8@5bv_eq!#7vj>LMEM!#<+%!#{]X!s}8A!s}-!$Mx$!#f'c>is6_upd_mode!#f{`3IS68is6_SIZE!#{Qe!$I_%3arr!v_k?!%&\'_fac!$,-t:ic_next!$'?u;ic_avail!t&z!u,$!$CHu<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!u+wdata_type!|Ek6disp6u!su_!$;@+pc6_di!%,2eRod67arm6_pc!$$q9x01C!%?;[<!%?;$_tra!$Uei5ENTRY!sqh;same_bloc!${Ti6M!%/{l8LREG_arm!z?k:RETC_othe!#8Yk9!sy$reg!#qck8LX_step!$4YF7!~Vs4SYN!%X5h8fl_guar!$dGs6LENEXT!uptDIST!$;&;!}s%!#Lt`!$bFZ!vz54LFI!%\3_<!z--b@!~b-!$DqZ!{08<!~j%!#E@$!s{k;!s{&refl!#7U8or!$gf3!s@,1".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*      ENGINE cut (         , the symex_open style;            ): text-local, statement-free Ltac. l1sx_open / l1sx_ob_*
   copied word for word from       's Lib/L1SymSplitE1.v (=          's symex_open / ob_* of G06 Ifw1         , renamed);
   u1sx_cut_<a> / u1sx_go_<a> =       's l1sx_cut_<a> / l1sx_go with Coq's `id` as the conjunct tag (no new Definition);
   J6U front ends l1sx_armP / l1sx_arm = InflArmLib6's arm_symexP / arm_symex over l1sx_open. Engine E1/SymEx2Tac unchanged. *)
(*          's symex_open (Ifw1 41f24d76 l.204-255), renamed *)
Ltac l1sx_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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

(*          's ob_sc .. ob_sok (Ifw1 41f24d76 l.256-294), renamed *)
Ltac l1sx_ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Ltac l1sx_ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Ltac l1sx_ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Ltac l1sx_ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Ltac u1sx_tag := lazymatch goal with |- ?G => change (id G) end.
Ltac u1sx_cut_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; u1sx_tag.
Ltac u1sx_cut_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; u1sx_tag.
Ltac u1sx_cut_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  u1sx_tag.
Ltac u1sx_go_sc := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_pins := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_vb := lazymatch goal with |- id ?G => change G; symex_auto end.
Ltac u1sx_go_fb := lazymatch goal with |- id ?G => change G; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto end.
Ltac u1sx_go_sok := lazymatch goal with |- id ?G => change G; try (split; [lia|]); try (split; [lia|]); symex_auto end.
(* a per-goal side sentence's fast path (ub10: a frame / stream disjointness goal `a <= b \/ c <= d` cost arm_side 1.0-1.7 s
   of failing lia / symex_auto over the whole context before its sep_side): each `sep` fact alone; else the original closer *)
Ltac u1sx_sepfast :=
  lazymatch goal with
  | |- _ <= _ \/ _ <= _ => match goal with H : sep _ _ _ _ |- _ => clear - H; unfold sep in H; lia end
  end.
Ltac l1sx_armP P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  l1sx_open s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Ltac l1sx_arm C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  l1sx_armP arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section HcrcBody.
  Variable v : icv.
  Hypothesis C : ictx v.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6_clear M -> ROM M.
  Hypothesis CRCN : crc32_null_run6j ROM.

  Ltac open_fixa HF :=
    let X := fresh in pose proof HF as X; unfold LFIXa, INF_FRAME in X;
    destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_hcje HJ :=
    let X := fresh in pose proof HJ as X; unfold HCJE in X;
    destruct X as (HF & G11 & G9 & G22 & G15 & G12 & G14); open_fixa HF.

  Definition hcj_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (11, EVar 47%nat);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (15, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat); (14, EVar 41%nat)].

  (* the low byte / low half of a wider cell *)
  Lemma cell_lo1_4 : forall mem a x, cell s6u_segs mem a 4 x -> cell s6u_segs mem a 1 x.
  Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn s6u_segs mem 4 (zw a) _ 1 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.
  Lemma cell_lo2_8 : forall mem a x, cell s6u_segs mem a 8 x -> cell s6u_segs mem a 2 x.
  Proof. intros mem a x H. unfold cell in *. rewrite (rdn_firstn s6u_segs mem 8 (zw a) _ 2 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity. Qed.

  (** the registers at the crc32(0, NULL, 0) call (+ 0x1a74's jal) *)
  Definition HCALL (r : iregs) (R : bvmap 5 word) : Prop :=
    getr R 1 = zw (addr! (AddrU.f_inflate + 0x1a6c)) /\ getr R 2 = zw (cv_sp v - 256) /\ getr R 11 = zw 0
    /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.

  (** the crc32 call, then + 0x1a78 .. the dispatcher .. TYPE's code *)
  Lemma hcrc_tail : forall s c r R M,
    is_mode s = HCRC -> LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) ->
    RINV (cv_NI v) (cv_NO v) r -> HCALL r R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 AddrU.f_crc32) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HM HRC HX RI HC.
    destruct HC as (A1 & A2 & A11 & A27 & A8 & A9 & A22 & A18 & A24 & A25 & A3 & A4).
    open_ictx C. pose proof HM as HM0. open_lmem HM0. open_frame Mfr. open_lx HX. open_rinv RI. unfold mapped in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (CRCN M R (cv_sp v - 256) (zw (addr! (AddrU.f_inflate + 0x1a6c))))
      as (R2 & mem3 & Hms2 & B10 & B2 & Hfr2 & AG & Hgrow).
    { unfold CRC_FR6J; clear - Csp; lia. }
    { clear - Csp; lia. }
    { intros x Hx. apply Mmap_f. unfold CRC_FR6J in Hx. clear - Hx. lia. }
    { apply ROMok. exact Mrod. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact A1. }
    { exact A2. }
    { exact A11. }
    change (reg_get R2 10) with (getr R2 10) in B10. change (reg_get R2 2) with (getr R2 2) in B2.
    assert (AG' : agree_out (SCR v) M mem3).
    { eapply agree_out_weaken; [exact AG|]. intros x Hx. unfold SCR, INF_FRAME, INF_SCRATCH, CRC_FR6J in *. cbn in Hx |- *. clear - Hx. lia. }
    pose proof (LMEM_agree_scratch v C s c r M mem3 HM Hput AG' Hgrow) as HM3.
    pose proof (RETC_agree_scratch v C (mkW s c r) M mem3 HRC AG') as HRC3.
    assert (HF3 : MFRAME v (ir_put r) (ir_put r) M mem3).
    { split; [lia|]. split; [exact Hgrow|].
      intros x N1 N2 N3 N4. rewrite (AG x) by (unfold in_franges, CRC_FR6J, INF_FRAME, INF_SCRATCH in *; cbn; clear - N1; lia); reflexivity. }
    assert (P27 : getr R2 8 = zw (cv_S v)) by (rewrite (Hfr2 (8%bv : reg) eq_refl); exact A27).
    assert (P8 : getr R2 18 = zw (cv_ZP v)) by (rewrite (Hfr2 (18%bv : reg) eq_refl); exact A8).
    assert (P9 : getr R2 9 = zw (cv_P0 v + ir_put r)) by (rewrite (Hfr2 (9%bv : reg) eq_refl); exact A9).
    assert (P22 : getr R2 25 = zw (ir_hold r)) by (rewrite (Hfr2 (25%bv : reg) eq_refl); exact A22).
    assert (P18 : getr R2 19 = zw (ir_bits r)) by (rewrite (Hfr2 (19%bv : reg) eq_refl); exact A18).
    assert (P24 : getr R2 23 = zw (ir_have r)) by (rewrite (Hfr2 (23%bv : reg) eq_refl); exact A24).
    assert (P25 : getr R2 26 = zw (cv_I0 v + ir_next r)) by (rewrite (Hfr2 (26%bv : reg) eq_refl); exact A25).
    assert (P3 : getr R2 3 = getr (cv_R0 v) 3) by (rewrite (Hfr2 (3%bv : reg) eq_refl); exact A3).
    assert (P4 : getr R2 4 = getr (cv_R0 v) 4) by (rewrite (Hfr2 (4%bv : reg) eq_refl); exact A4).
    clear Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Mleftc Moutc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W.
    clear Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb.
    pose proof HM3 as HM3'. open_lmem HM3'. open_frame Mfr. unfold mapped in *.
    (* + 0x1a78 .. + 0x1a9c: ra := 16209, mode := TYPE, check := 0, strm->adler := 0, a3 := s0, a1 := flush, j + 0x170 *)
    l1sx_armP [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, ELit 0); (9, EAdd (EVar 37%nat) (EVar 38%nat));
                (25, EVar 40%nat); (19, EVar 41%nat); (23, EVar 36%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      ilS 20%nat (@nil bool) [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a6c))) mem3 s6u_rom) R3 HR3 Hfr3 Hms3.
    5: u1sx_cut_sok.
    10: u1sx_go_sok.
    9: u1sx_go_sok.
    8: u1sx_go_sok.
    7: u1sx_go_sok.
    6: u1sx_go_sok.
    5: u1sx_go_sok.
    4: l1sx_ob_fb.
    3: u1sx_cut_vb.
    28: u1sx_go_vb.
    27: u1sx_go_vb.
    26: u1sx_go_vb.
    25: u1sx_go_vb.
    24: u1sx_go_vb.
    23: u1sx_go_vb.
    22: u1sx_go_vb.
    21: u1sx_go_vb.
    20: u1sx_go_vb.
    19: u1sx_go_vb.
    18: u1sx_go_vb.
    17: u1sx_go_vb.
    16: u1sx_go_vb.
    15: u1sx_go_vb.
    14: u1sx_go_vb.
    13: u1sx_go_vb.
    12: u1sx_go_vb.
    11: u1sx_go_vb.
    10: u1sx_go_vb.
    9: u1sx_go_vb.
    8: u1sx_go_vb.
    7: u1sx_go_vb.
    6: u1sx_go_vb.
    5: u1sx_go_vb.
    4: u1sx_go_vb.
    3: u1sx_go_vb.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    2: try (first [ u1sx_sepfast | arm_side ]).
    1: try (first [ u1sx_sepfast | arm_side ]).
    all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "HT3 LEFT" G end.
    set (Ma := wbytes mem3 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16191)) in *.
    set (Mb := wbytes Ma (zw (cv_S v + 40)) (Z_to_le_bytes 8 0)) in *.
    set (Mc := wbytes Mb (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 0)) in *.
    set (s2 := iset_mode (iset_check s icrc32_init) TYPE). set (c2 := icset_adler c icrc32_init).
    assert (HMa : LMEM v (mkW (iset_mode s TYPE) c r) Ma).
    { apply (LMEM_store_scalar v C s c r _ mem3 8 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h mem3 (cv_S v) _ s TYPE (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMb : LMEM v (mkW (iset_check (iset_mode s TYPE) 0) c r) Mb).
    { apply (LMEM_store_scalar v C _ c r _ Ma 40 _ HMa); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_check_h Ma (cv_S v) _ _ 0 (lm_sc _ _ _ HMa)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HMc : LMEM v (mkW s2 c2 r) Mc).
    { replace s2 with (iset_check (iset_mode s TYPE) 0) by (subst s2; unfold icrc32_init; destruct s; reflexivity).
      exact (LMEM_store_adler v C _ c r Mb 0 HMb Hput). }
    assert (HRC2 : RETC v (mkW s2 c2 r) Mc) by (subst Mc Mb Ma; retc_tower C HRC3).
    pose proof (icset_adler_facts c icrc32_init) as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
    assert (HX2 : LX v (mkW s2 c2 r)).
    { apply (LX_step0 v s c r s2 c2 r HX NH NB); subst s2 c2; try reflexivity;
        first [exact Xret | rewrite U9; exact Xmsg | live_mode_tac | bk_side]. }
    arm_disp C HMc Hfr3 R4 Hms4 G26 Hfr4.
    exists R4, Mc, (arm6_pc (is_mode s2)). split.
    { eapply msteps_trans; [| exact Hms4]. eapply msteps_trans; [exact Hms2 |]. subst Mc Mb Ma. by_run Hms3. }
    cbn [arm_post]. split; [reflexivity|]. split; [| split].
    - split; [exact HMc|]. split; [exact HRC2|]. split; [exact HX2|].
      unfold LREG_arm, LVARS; cbn [w_r]. split; [lfix_close2 Hfr4 Hfr3 HR3|]. split; [| intros _; exact G26].
      regs_via2 Hfr4 Hfr3; first [assumption | match goal with |- ?G => idtac "HT REG LEFT" G end].
    - unfold same_blocks; cbn [w_s]. subst s2. split; [| split]; first [reflexivity | destruct s; reflexivity].
    - cbn [w_r]. subst Mc Mb Ma.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      exact HF3.
  Qed.

  (** + 0x1a20 .. the crc32 call: no check (wrap & 4 = 0) or the check matches; INITBITS on the way *)
  Lemma hcrc_B1_ok : forall s c r1 R M,
    cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom)
      /\ HCALL (irset_bits (irset_hold r1 0) 0) R1.
  Proof.
    intros s c r1 R M Hhd Hok HM HJ RI Hwr Hckr. open_hcje HJ.
    open_ictx C. open_lmem HM. open_rinv RI. unfold mapped in *.
    pose proof (is6_wrap_h _ _ _ _ Msc) as C16. pose proof (is6_check_h _ _ _ _ Msc) as C32. pose proof (is6_head_h _ _ _ _ Msc) as C48.
    rewrite Hhd in C48. pose proof (cell_lo1_4 _ _ _ C16) as C16b. pose proof (cell_lo2_8 _ _ _ C32) as C32b.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    pose proof (Z.mod_pos_bound (is_check s) (2 ^ 16) ltac:(lia)) as Hckr16.
    destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [Hw4 | Hw4].
    - (* wrap & 4 = 0: no compare *)
      l1sx_armP hcj_pins ilS 30%nat [true; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32)] v r1 [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: u1sx_cut_vb.
      34: u1sx_go_vb.
      33: u1sx_go_vb.
      32: u1sx_go_vb.
      31: u1sx_go_vb.
      30: u1sx_go_vb.
      29: u1sx_go_vb.
      28: u1sx_go_vb.
      27: u1sx_go_vb.
      26: u1sx_go_vb.
      25: u1sx_go_vb.
      24: u1sx_go_vb.
      23: u1sx_go_vb.
      22: u1sx_go_vb.
      21: u1sx_go_vb.
      20: u1sx_go_vb.
      19: u1sx_go_vb.
      18: u1sx_go_vb.
      17: u1sx_go_vb.
      16: u1sx_go_vb.
      15: u1sx_go_vb.
      14: u1sx_go_vb.
      13: u1sx_go_vb.
      12: u1sx_go_vb.
      11: u1sx_go_vb.
      10: u1sx_go_vb.
      9: u1sx_go_vb.
      8: u1sx_go_vb.
      7: u1sx_go_vb.
      6: u1sx_go_vb.
      5: u1sx_go_vb.
      4: u1sx_go_vb.
      3: u1sx_go_vb.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1w LEFT" G end.
      exists R1. split; [by_run Hms1|].
      symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (25%bv : reg) as A22.
      symex_reg HR1 (19%bv : reg) as A18. symex_reg HR1 (23%bv : reg) as A24. symex_reg HR1 (26%bv : reg) as A25.
      unfold HCALL. repeat match goal with |- _ /\ _ => split end;
        first [ exact A1 | exact A22 | exact A18 | exact A24 | exact A25
              | rewrite A11; reflexivity | rewrite A1; reflexivity | rewrite A22; reflexivity | rewrite A18; reflexivity
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "HB1w HCALL LEFT" G end ].
    - destruct Hok as [Hok | Hok]; [contradiction|].
      assert (Hck' : ir_hold r1 = is_check s mod 2 ^ 16) by (rewrite Hok; change 65535 with (Z.ones 16); apply Z.land_ones; lia).
      l1sx_armP hcj_pins ilS 30%nat [false; false; true] [RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0)] (@nil (Z * expr))
        [(45%nat, 8); (46%nat, 2 ^ 16); (47%nat, 2 ^ 32)] v r1 [is_wrap s; is_check s mod 2 ^ 16; is_flags s mod 2 ^ 32] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      5: l1sx_ob_sok.
      4: l1sx_ob_fb.
      3: u1sx_cut_vb.
      34: u1sx_go_vb.
      33: u1sx_go_vb.
      32: u1sx_go_vb.
      31: u1sx_go_vb.
      30: u1sx_go_vb.
      29: u1sx_go_vb.
      28: u1sx_go_vb.
      27: u1sx_go_vb.
      26: u1sx_go_vb.
      25: u1sx_go_vb.
      24: u1sx_go_vb.
      23: u1sx_go_vb.
      22: u1sx_go_vb.
      21: u1sx_go_vb.
      20: u1sx_go_vb.
      19: u1sx_go_vb.
      18: u1sx_go_vb.
      17: u1sx_go_vb.
      16: u1sx_go_vb.
      15: u1sx_go_vb.
      14: u1sx_go_vb.
      13: u1sx_go_vb.
      12: u1sx_go_vb.
      11: u1sx_go_vb.
      10: u1sx_go_vb.
      9: u1sx_go_vb.
      8: u1sx_go_vb.
      7: u1sx_go_vb.
      6: u1sx_go_vb.
      5: u1sx_go_vb.
      4: u1sx_go_vb.
      3: u1sx_go_vb.
      2: l1sx_ob_pins.
      1: l1sx_ob_sc.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HB1 LEFT" G end.
      exists R1. split; [by_run Hms1|].
      symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (25%bv : reg) as A22.
      symex_reg HR1 (19%bv : reg) as A18. symex_reg HR1 (23%bv : reg) as A24. symex_reg HR1 (26%bv : reg) as A25.
      unfold HCALL. repeat match goal with |- _ /\ _ => split end;
        first [ exact A1 | exact A22 | exact A18 | exact A24 | exact A25
              | rewrite A11; reflexivity | rewrite A1; reflexivity | rewrite A22; reflexivity | rewrite A18; reflexivity
              | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
              | match goal with |- ?G => idtac "HB1 HCALL LEFT" G end ].
  Qed.

  (** HCRC after NEEDBITS(16), the check passes (or is off): to TYPE *)
  Lemma hcrc_B_ok : forall s c r1 R M,
    is_mode s = HCRC -> cv_hd v = 0 -> (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M
           (ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) (irset_bits (irset_hold r1 0) 0))) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode Hhd Hok HM HRC HX HJ RI Hwr Hckr.
    destruct (hcrc_B1_ok s c r1 R M Hhd Hok HM HJ RI Hwr Hckr) as (R1 & Hms1 & HC1).
    assert (RI2 : RINV (cv_NI v) (cv_NO v) (irset_bits (irset_hold r1 0) 0)).
    { clear - RI. destruct RI as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11). destruct r1; cbn in *.
      unfold RINV; cbn; repeat split; lia. }
    set (r2 := irset_bits (irset_hold r1 0) 0) in *.
    assert (HM2 : LMEM v (mkW s c r2) M) by (apply (LMEM_regs v s c r1 c r2 M HM); reflexivity).
    assert (HRC2 : RETC v (mkW s c r2) M) by (eapply RETC_regs; [exact HRC | reflexivity]).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    open_lx HX.
    assert (HX2 : LX v (mkW s c r2))
      by (apply (LX_step0 v s c r1 s c r2 HX NH NB); try reflexivity; first [exact Xlive | exact Xret | exact Xmsg | bk_side]).
    destruct (hcrc_tail s c r2 R1 M Hmode HM2 HRC2 HX2 RI2 HC1) as (R' & M' & pc' & Hms2 & HP).
    exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    apply (arm_post_rebase v s c r1 c r2); [reflexivity | exact HP].
  Qed.

  (** HCRC after NEEDBITS(16), wrap & 4 set and the check fails: BAD *)
  Lemma hcrc_bad_ok : forall s c r1 R M,
    is_mode s = HCRC -> Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> HCJE v (is_flags s mod 2 ^ 32) c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> 0 <= is_wrap s < 8 -> 0 <= is_check s < 2 ^ 64 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1a14))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)) R' M' pc'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflGzHcrc2 ()) [] "#;?Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3p'4p'5g0000g001PS10g002hg004@g004lS11g005JS12g005oS13g006TS14O1O1S15O1S16g0079S17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g007\S1@Q!sv&!sX$AO1S1BO1pB1000S1Cg008>S1Dg008XS1Eg0096S1Ff4O1g00:NS1GO3g00;cS1HQ1DQ!sJ$<<S1Ig00<ZS1Jf5!sR$>2S1KQ!tm%LO2g00>PS1MO3O1Q!sa->nS1Nf4O1Q!sh$@FS1Of6O1Q1KQ12!s%O!v-&PO1S1QO1S1RO1S1SO1!s$82O3!tu$A_S1Tp,1vg00BkS1Uf7f6f5O3f3!u_$D@S1Vp,1vQ1Uf8f7f6O3f4!sA$EJS1W!sA'9f8f7O3!u_$FRS1X!sz&G_S1Yg00H?S1Zf:!tB$IXS1[!uW$!x5,\!s6$!x+$]O2S1^O2!sz&5g00J5S1_g00KHS1`p,1v!sn$LSS1a!s4%f9!ta$M^S1bg00N9S1cQ1MQ1Jf<O1!td$NUS1d!s7&!t;$!xq$eO2O2Q1bQ!sV&Of=O1O2Q1d!s2&Q1[Q!tl&!ym$fO2S1gO2O2f3Q!u]%Q1YQ1Zf>O1Q!u-$=f<f;O5Q!tY$O1S1hp,1vf<!t7&D!zM%P@S1if<g00QAS1jQ16!xb'!{e$kO1S1lg00QdS1mO3S1nO2S1og00R@S1p!tC&?!tC&O1O3!t++Q1if<Q!sz0!zF$qO1S1rQ!su%sO2S1tQ1pg00SDS1ug00SaS1v!v~+TlS1w!v-%!t,C!}I%!zD,xO1S1yO1S1zO1S1{!tB&|O2S1}Q1pQ1N!t#$!s}?!{'$~!s`%20O2!s]$ug00VCS21!tt+WNS22!ttFyO1S23!su&4!su$g00XfS25!tY,!s_73Q!|c$26O1S27!sg&8!sg'Z>S29!sg'O2!s$'g00[VS2:Q1?Q1?Q2:Q1CQ1C!s/$E!s%$bg00\0S2;g00]3S2<g00^?S2=p,2fxf@g00_@S2>Q1=!tU'!w++3!~S'3!s%7qO1S2?O1S2@O1S2AO1S2BO1S2C!~i7S2DO2S2Ef?g00_fS2FO5Q!tT'2Q!tO$f0O2S2Gf1Q2FO5S2H!||$a1S2I!~_'CfBfAO3!sl$b?S2Jg00cVS2Kg00d6S2LQ1Ug00dVS2MfCg00f0S2N!vG$gDS2OfBg00h^S2PO2fAO3O3f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f0Q!|}&>!|}-Q1if?Q1n!y[&!|H$B!|H;?Q1s!z+'Q!{u'Q1wf@!yz8?Q1|!sU&N!sI$!sG5!z|,Q!zw'Q22!sv<!z\&Q25!sv,!sD-!z9%Q29!sD'!z4,!so0@!ug2C!ug;@!ug;A!to8@!ug/A!ug6@!ug;!sv;!ug-A!ug3@!ug/A!ug1Q!|n@Q2;Q2<!{1+DQ2EfC!{#$Q2HO3Q!zz,GfFfEO3fCQ2JQ2KQ!zk$Q2MfGQ2NO2Q2OfFQ!zW$E!zW1!zP'!zJ'!zD/!u7'B!wM2E!wM;C!wM;D!vU8C!wM/D!wM6C!wM;!sv;!wM-D!wM3C!wM/D!wM2!sm/D!u<;E!tD8D!u</E!u<6D!u<;!sv;!u<-E!u<3D!u</E!u</!yaPHQ2EfG!ya8KfJfIO3fG!ya3K!ya+J!ya%I!yaUF!vz;G!v&8G!vz/H!vz6G!vz;H!sv:!vz-H!vz3G!vz/H!vz0!sk/H!tc/I!tc6H!tc;I!tc8H!tc/I!tc3H!tc/I!tc,!x]PLQ2EfK!x]8OfNfMO3fK!x]3O!x]+N!x]%M!x]UJ!vI/K!vI6K!vI;L!vI8K!vI/L!vI3K!vI/L!vI-!si/L!t@;M!t@8L!t@/M!t@3L!t@/!sD&!waRPQ2EfO!wa8SfRfQO3fO!wa3S!wa+R!wa%Q!waUN!u~;O!u~8O!u~/P!u~3O!u~/P!u~+!sg/P!sg/Q!sg3P!sg/!sD'!veOTQ2EfS!ve8WfVfUO3fS!ve3W!ve+V!ve%U!veUR!uM/S!uM3S!uM/T!sD%fE!#Cf&T!vA2U!#I%&\!#Hq%Q!sb$g00j@S2Rg00j]S2S!#63&!#Gx'<O1S2TO1S2UO1S2VO2S2WO1S2X!x32!t/+e!t/&Y!t/'khS2Z!t#%O1S2[!s_;KQ!#He$!tp']!sg'm2S2^!sg,_!sg=14O1!sd&`!z?&K!#J$02!s+-SO1S2a!s{%b!v_$1S2c!s/'dO1S2e!t:>!#O6'2f!tB&gO2Q1ig00n=S2h!{]'gO2S2i!x%/!sl+L!s_&j!s_$Q!sZ,jO2S2k!#CRYYQ2EfX!zn8\f[fZO3fX!zn3\!zn+[!zn%Z!znUWQ!yl$!y14XQ!x{$!xh4XQ!xR$!x?4XQ!x+$!wC4X!vj$Q!vj1X!vK$Q!vK0!s[/Y!tK:Y!tK:Y!tK:Y!tK7Y!tK3!wnP]Q2Ef\!wn8`f_f^O3f\!wn3`!wn+_!wn%^!wnU[!v1:\!v1:\!v1:\!v17\!v14!sY/]!t1:]!t1:]!t17]!t11!w:PaQ2Ef`!w:8dfcfbO3f`!w:3d!w:+c!w:%b!w:U_!uo:`!uo:`!uo7`!uo2!sW/a!so:a!so7a!so/!v^PeQ2Efd!v^8hfgffO3fd!v^3h!v^+g!v^%f!v^Uc!uU:d!uU7d!uU0!sU/e!sU7e!sU,!v&PiQ2Efh!v&8lfkfjO3fh!v&3l!v&+k!v&%j!v&Ug!u;7h!u;,g00oHp,1vp,1CO2g010T!#9U/!#;v2g011TS2l!s<-O2d!y{$1g0127!ss,!vl$cQ1uQ1ug013Bg014PS2m!t6$5_S2nO2Q!#?/&!sV&d!s7+!#gV,SO1S2oO2S2pO2!u>$EQ1YQ!#?j/:O1S2qO2S2rQ1MO3S2sO2S2t!t;$70!te2dQ1MQ!#>h'2S2u!s='u!s=+!#ac/!#c;$vO1S2wO1S2xO1S2yO2S2zQ!td2!se+eO2S2{!t\&|O2S2}!t\$8;!t\8Z!t\,~!t\-Z!t\6!#@6'2xO1O1S30!#?q$!s3%1O2S32!te3!sn'!vC$33!te%34O2S35!te$9E!te81!te+36!te-!#Hy&!#m]&O!t?%S37!xf'L!sB-S38!s_$`!xJ4RO1S39O2S3:O2S3;O2O2S3<!t`$:P!t`7!#T^&O2S3=!t`,!#Tu+a!t`2>!t`'M!sB-S3?!s_$!s7&Q!tM%@!tM%A!tM$;[p!{34Mg01<fS3B!t2+!tO+!s:'g01>1S3C!tT0g01?<S3D!#3i&EQ!sG'!wO&E!s='B!s=-!t,&!up'!sz-1c!sg-!vk+2Q1kO1S3FO1S3G!#<C,!se%!u'-!y,'!t=+2qO2!tB&!s$'g01?V!uy9@dS3H!vi,I!t^$!s7&!tX$xO1S3JO2S3K!so$B2!so9C?S3L!te,dQ!s4'Q!#rz$g01DL!sa2!sd,EZS3M!sd0M!sd0!sU2FeS3N!sU0N!sU5!sR&H0S3O!sR0O!sR0!tk&I<p!#6<-JKS3Pg01Jg!s=0L3S3Q!~x,2y!s<$M?!uO-3Q!}Y,31!sF$NK!uo/!{b%!|`-R!sZ$!}>5!#|s$g01OW!sf5!{f-SQ3Q!|D7!sf+Pc!tn1!yB+!zF,g01Qo!ua0S<S3TQ2R!s%$!#7G&2mO2S3UQ2nO2S3VQ1uQ2m!s4&W!v604g01T=!tF/TQ3VQ3W!v<04g01UJ!sL/R!sO-!v144!uI+V!v1/3S!s[,!u~5!s[,Wd!t^7!v+54g01Y1!sR1!uR-!u84Z>!sR>!u;5g01[K!sX=!u86g01\X!sX=!u89]ep!vv3!u/-!v|@_!~C/!v|%!sa/!w&?`?!tv2!s^-!tv9aL!sX2!tg3!v0:bYp!uV4!sa4!tA6!ty+cfp!u\3!t84!sg@e3!sg-1c!#A$62Q3F!#=c$XO2S3Y!|i$f@!s^132Q3V!s@$gOp!#D|$p+01Np+01Mp+01LO3p+01Jp+01F!us$h[!s7$O1g01ikS3Z!s^-O!sc,O3S3!sP$Kp+01G!sa$k6!s7$!w`+g01lB!yf,!#9S+S3\g01mLg01nfS3]Q3[O1g020:S3!#BP'O4g021E!tM-P!tR,O3S3_!u7$p+01H!sR$2RS3`Q2<!s=$!#AOB5O1S3aO1S3bO1S3cO1S3d!vn%eO2S3fQ1\g023US3gQ3gg0244S3h!sH%i!sx1!s%$3!#[B$3jO1S3kO1S3lO1!uL$4SS3mQ1Eg025eS3nQ3]Q3_O1!u[$7g027=!u[-Q!u`,O3S3op!wq'IO4Q!uV+M!uVCz!#Cu+!w8%pQ1\Q!u0%2CO1Q!ta'8JS3q!ta$o!ta-9b!ta-R!tf,O3S3rp!xt'J!ta/N!taC2Q3b!td0!tf$sQ1LQ!w&$Q3iO1S3tO1S3u!sg-2!s/1!vz$v!so1!uD+;0S3w!uD$r!uD-<I!uD-S!uI,!{c%!yh$KO4Q1HQ3EO1S3x!uL,P!#BM,!#LQ%3gQ3h!}n-!tK+=US3yQ3]!t7&T!t<,O3S3z!t_'!~D'2>o!te$3zp!xa'L!vo/P!#3|,!tI2!#44+!tI&@:S3{g02ASS3|Q!t:,g02Bg!us-!tg-O3S3}p!xH'M!tH/!#>3-!tH3wg02D3S3~Q3}!wA0EGS40Q3|!s>&!tL&Fa!tL-V!tQ,O3S41p!wP'N!}w$Glp,1v!s;$Q3|Q41O1O3g02I6!sj-W!so,!x,%!w$$O!sg$JAS42!sj'SO2g02KN!sb-X!sg,O3S4!se$!v'$P!se$L[S44!uy&TQ1uQ3U!zE,!z1+2!zl'!s%%uO1S45O1S46O1S47O1S48g02M]S49Q3~Q43!s]$5g02O4!t[-Y!t`,O3S4:p!v:'QO4Q!tV+U!tV&2yO2Q!t#$PBS4;!t#$:!t#+Q!#7L-Z!t+,!v@%!vL$R!uY$RhS4!s~$V!#@2$!v~$Sl!sd-[!si,!sd%!vN$SO4Q!s_%!#Bk03g02U:!se-\!sj,!se%!uX$T!se+X!#@r/3g02VH!se-]!sj,!se%!u>$U!se+Y!#=I53g02WV!sk-^!sp,!sk%!uE$VO4Q3x!sn&[!#<m53!}O%f7Q!y[,[!#Ii%E!{J%Xdg02Y;S4=!s9%!yy$Y[S4>!s6%f1f0!w-$Z;O3S4?!x6,_Q1uQ2Wf1O2S4@!x8%[LS4AQ1=!#kt0>Q16f!#J]%S4BO5!te%i231opB1123i241r!s1$4Q1b!t2,\!t2%!#6z39O1S4CO1O1S4D!s,%EO2S4FQ48!#NR'O5!sr;2TO1S4GO2S4H!sX$f!sR=!tF,QO1S4I!|B'S4J!uj%\6S4K!#8x32Q!#<k$O2O1S4L!t-G2!#PP$4MO1S4N!uL%O!t9%P!t9&SS4Q!#920!$<x&!#q_$O1S4R!tp&1S4SO1S4T!tJGyO1S4UO1S4V!uU'WQ48!#:R0!$>14!s;$2@!t@'!s$3S4X!tK=3k!t6%YQ48Q2d!wt>AO1S4ZO2S4[!sR$R!#Fm,LO2S4\!sc>wO1S4]O2S4^!uG$!#=h=!s%1!wN%_!uL7`O2S4a!tC=4VO1S4bO2S4c!u$&!#V#/5O1S4dO2S4e!v>>jO1S4fO2S4g!u063l!v]%h!sh;!uj$i!{E$p!ty>U!sm%j!sO$s!sO:2qO2S4k!tU3!}'%lO5!t%6eO2S4m!w9=2Q4!$D@+2S4nO5!#Y|+!s$3!#hFNp+01aQ2Ep+01!#o07p+01dp+01cp+01b!#6O$!#o<2!sK$!#h[&!sS$Q2PO2!sX&!#haJ!to$!#63-aQ4@Q48Q!#5\+!#5W$!#5R5_Q!#4}?_Q!#4j9_Q4J!t1$L!s?5P!s?$T!s?5!~K$!}d4_Q!}T:_Q!}A%!}04_Q!|u%!|+4_Q!{q%!{X4_Q!{E%!{/4_Q!z|:_Q!zl:_Q!za%!zP1_Q!zE%!yxB!so/`!wAA`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA;`!wA8`!wAF!~9Se!~9&d!~9;hp+01gp+01f!~9%d!~96h!~9/g!~9+!#vxL!uZ+b!yBAc!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB;c!yB8c!yBG!sm/d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx;d!vx8d!vxD!}:Si!}:&h!}:;lp+01kp+01j!}:%h!}:6l!}:/k!}:+j!}:Uf!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy;g!xy8g!xyE!sk/h!v];h!v];h!v];h!v];h!v];h!v];h!v];h!v];h!v];h!v];h!v]8h!v]B!|VSm!|V&l!|V:20p+01op+01n!|V%l!|V520!|V/o!|V+n!|VUj!x^;k!x^;k!x^;k!x^;k!x^;k!x^;k!x^;k!x^;k!x^;k!x^;k!x^8k!x^C!si/l!vB;l!vB;l!vB;l!vB;l!vB;l!vB;l!vB;l!vB;l!vB;l!vB8l!vB@!{xR21!{x%20!{x;4p+023p+022!{x$20!{x64!{x-23!{x'22!{xUn!xC;o!xC;o!xC;o!xC;o!xC;o!xC;o!xC;o!xC;o!xC;o!xC8o!xCA!sg-20!v#:20!v#:20!v#:20!v#:20!v#:20!v#:20!v#:20!v#:20!v#720!v#>!{BS5!{B&4!{B;8p+027p+026!{B%4!{B68!{B/7!{B+6!{BT22!x$;3!x$;3!x$;3!x$;3!x$;3!x$;3!x$;3!x$;3!x$83!x$?!se/4!ud;4!ud;4!ud;4!ud;4!ud;4!ud;4!ud;4!ud84!ud<!zdS9!zd&8!zd;!t>$;p+02:!zd%8!zd6<!zd/;!zd+:!zdU6!we;7!we;7!we;7!we;7!we;7!we;7!we;7!we87!we=!sc/8!uI;8!uI;8!uI;8!uI;8!uI;8!uI;8!uI88!uI:!z-S=!z-&<!z-;@p+02?p+02>!z-%<!z-6@!z-/?!z-+>!z-U:!wJ;;!wJ;;!wJ;;!wJ;;!wJ;;!wJ;;!wJ8;!wJ;!sa/<!u-;<!u-;<!u-;<!u-;<!u-;<!u-8<!u-8!yPSA!yP&@!yP;Dp+02Cp+02B!yP%@!yP6D!yP/C!yP+B!yPU>!w/;?!w/;?!w/;?!w/;?!w/;?!w/8?!w/9!s_/@!tk;@!tk;@!tk;@!tk;@!tk8@!tk6!xrSE!xr&D!xr;Hp+02Gp+02F!xr%D!xr6H!xr/G!xr+F!xrUB!vl;C!vl;C!vl;C!vl;C!vl8C!vl7!s]/D!tP;D!tP;D!tP;D!tP8D!tP4!x<SI!x<&H!x<;Lp+02Kp+02J!x<%H!x<6L!x</K!x<+J!x<UF!vQ;G!vQ;G!vQ;G!vQ8G!vQ5!s[/H!t5;H!t5;H!t58H!t52!w^SM!w^&L!w^;Pp+0!w6%N!w^%L!w^6P!w^/O!w^+N!w^UJ!v6;K!v6;K!v68K!v63!sY/L!sr;L!sr8L!sr0!w$SQ!w$&P!w$;Tp+02Sp+02R!w$%P!w$6T!w$/S!w$+R!w$UN!us;O!us8O!us1!sW/P!sW8P!sW-!vJSU!vJ&T!vJ;Xp+02Wp+02VO3S4o!sS&!vM4X!vM/W!vM+V!vMUR!u[8S!u[-!vs%!%Vq%4o!vC%3D!s%&!$b9%Jp+02YO1Q4d!$n:%!s;/!$EO%!$q'-!sE0MO3S4pQ1cQ1eg02]1S4q!sC&O2S4r!{H$!t;61\O3!s>72f!s>93J!tk:PO1S4s!$d<&S4t!tw&!u_$!u$+!tc+!u$$!t/-F!s>&g02^JS4u!t4,!s@'Q2NO3O2S4v!y{&rQ1c!sw-!$f='3DQ3!yS$1c!vU'!sM,O2!$gt3[Q1\!sG/!$|K,g02__S4w!tT,O1!uI'!tl%Z!uF4b!sA44Q!x&&S4x!u0$v!v+'9p+02WO1Q4;!s0&!$yt%!so%4xQ4p!ud&t!uH&4KQ3:O1S4y!t0,O!$c4$!t?+3:O!#Cv'!yF-g02`nS4z!tC'!$]#'!$xE$!t,%yg02bDS4{!t_'!t&$!s5+!t&&!sW-!uS%g02c[S4|p+02X!s\%cQ!s5+Q1KQ4_O1S4}!sd'!va'g02e2S4~!vf0!v=&!s;,!{d0g02fNS50!yL0gYS51p!xS2!sG/i1S52!{;5Z!{k:Z!{k:Z!{k7ZO1Q!{c,!$7B$!wI/O!#<fUZ!#5@%Y!#5@:]p+02\p+02!$J;$2Y!#5=5]!#5=-\!#5='[!#5=K!#4U7[!#4U6[!#4U@[!xK+cQ1e!}#&[!}#$!#4J5[!w]:[!w]:[!w]7[!w]0!#4?=\!#4?9\O1Q!#4:3\!#4:+5!u^'!uI-\!{d+!t%+!#4IE\!#4IB\!#4I1Q!#4D'\!#4D9\!#4D<\!#4D/54Q1bQ5!},+9p!{9';!s0&!#4D/54!w'0!t5'!~51!sC/!x56\!x5:\!x57\!x50!#3~&y!uB,!#5V-\!#5V<Q!#5Q$Z!#5Q;!#5=%Z!#5L0Z!#5L<!#58%[!#5G0!z5$!#5?3!#4}%\!#5:6\!|I5!#55'\O1Q!#50$\!#503!sB$!#5'5]!w=:]!w=:]!w=7]!w=0S55!#5-9!|c;]!|c:]!|c7]!|c-6!|c5]!|c1]!|cI]!|cC]!|c<]!|c:]!|c=]!|c17!x4$6!v1'!|c$[!|c+[!|c37!x/5!|c+55Q!{[2]!{[1]!{[D[!{[C[!{[1[!{[D\!{[1\!{[?]!{[7]!{[>]!{[+]!{[4]!{[:^!{[:^!{[:^!{[7^O!#=`B!#=^R^!#=^%]!#=^:ap+02`p+02_!#=^$]!#=^5a!#=^-`!#=^'_!$P]L!}Y7_!}Y:_!}Y7_!}Y+!}V5_!}V1_!}VI_!}VC_!}V<`!}V:`!}V=`!}V18!sd1!s|'!un5`!un+!vZ'!~&$^!~&+^!~&38!yi0`O!#;g=`!zs:`!zs:`!zs7`!#;g?`!#320`!#32C^!#32B^!#320^!#32C_!#320_!#32>`!#326`!#32=`!#32'`!#323`!#329a!w=:a!w=:a!w=7a!#;g19!#357!zt/a!zt:a!zt=a!zt1:!zt6a!zt7a!zt9_!zt+_!zt3:!v@5!#9x+9!yl3a!yl1a!ylD_!ylC_!yl1_!ylD`!yl1`!yl?a!yl7a!yl>a!yl+a!yl4a!yl:b!yl:b!yl:b!yl7b!#9xA!#9vRb!#9v%a!#9v:ep+02dp+02c!#9v$a!#9v5e!#9v-d!#9v'c!#^mL!{j'c!{j:d!{j=d!{j1;!{j6d!{j7d!{j9b!{j+b!{j3;!wQ0d!#7`>d!x[:d!x[:d!x[7d!#7`?d!|r1d!|rDb!|rCb!|r1b!|rDc!|r1c!|r?d!|r7d!|r>d!|r+d!|r4d!|r:e!w=:e!w=:e!w=7e!#7`1<!|u6!z`5e!z`=e!z`1=!z`6e!z`7e!z`9c!z`+c!z`3=!v+5!#7L+<!yX3e!yX1e!yXDc!yXCc!yX1c!yXDd!yX1d!yX?e!yX7e!yX>e!yX+e!yX4e!yX:f!yX:f!yX:f!yX7f!#7L?!#7JRf!#7J%e!#7J:ip+02hp+02g!#7J$e!#7J5i!#7J-h!#7J'g!#`zN!{;/g!{V=g!{V1>!{V6g!{V7g!{V9e!{V+e!{V3>!w=0g!#78>g!xG:g!xG:g!xG7g!#78?g!|^1g!|^Df!|^Cf!|^1f!|^Dg!|^1g!|^?h!|^7h!|^>h!|^+h!|^4h!|^:i!w=:i!w=:i!w=7i!|^A!vt2g!vtCg!vt1g!vtDh!vt1h!vt?i!vt7i!vt>i!vt+i!vt4i!vt:j!vt:j!vt:j!vt7j!vt>!#4RRj!#4R%i!#4R:mp+02lp+02k!#4R$i!#4R5m!#4R-l!#4R'k!#WnL!xu-i!xuCj!xu1j!xuDk!xu1k!xu?l!xu7l!xu>l!xu+l!xu4l!xu:m!xu:m!xu:m!xu7m!xu?!vT5k!vT1k!vTDl!vT1l!vT?m!vT7m!vT>m!vT+m!vT4m!vT:n!vT:n!vT:n!vT7n!vT<!|ISn!|I&m!|I:31p+030p+02o!|I%m!|I531!|I-30!|I+o!#a9N!xU/m!xU1m!xUDo!xU1o!xU>30!xU6!s;%!xU9!sB$!xU$30!xU3!sB%!xU531!xU9!s>$!xU6!s>$!xU3!s;$!xU:!u~9!to'c!s5,!u~=1!u~71!u~>1!u~+1!u~41!u~:2!u~:2!u~:2!u~72!u~:!{SR32!{S%31!{S;5p+034p+033!{S$31!{S65!{S/4!{S'33!{SS!x#02!x#12!x#?4!x#74!x#>4!x#+4!x#44!x#:5!x#:5!x#:5!x#75!x#;!uK55!uK75!uK>5!uK+5!uK45!uK:6!uK:6!uK:6!uK76!uK8!zJS6!zJ&5!zJ;9p+038p+037!zJ%5!zJ69!zJ/8!zJ+7!#MnT!w7%7!wL77!wL>8!wL+8!wL48!wL:9!wL:9!wL:9!wL79!wL9!tj/9!tj+9!tj49!tj::!tj::!tj::!tj7:!tj6!y6S:!y6&9!y6;=p+03<p+03;!y6%9!y66=!y6/<!y6+;!y6L!vk+;!vk+;!vk4<!vk:=!vk:=!vk:=!vk7=!vk0S5?!vn&!$7d6!sS%d!sh6!z~2!sE4!{Z$!#y++3!&ny$2O2Q5?!#7W%1M!sW&>!#7R&!s5+Q4sO2O2fQ!ta6>!ta7>!taA>!ta7!tE$S5@!td$!t65?!t67?!t6A?!t67?!uq%!ul3@!ul1@!ul+S5A!#Z?/!sE,!t\3@!t\2!sZ2A!sZ7A!sZ/!tb3B!tb1B!tb-B!#NO'!sB-dO3g02jGS5CQ1EQ4d!sF$!sz&f0O2S5DQ1cf0!sm&i251z!{t$5S5Eg02jeS5Fg02kES5GO1g02l1S5HQ!s3'QS5IQ1E!s3%oS5J!s3'mMS5Kg02n1S5L!s;'n\S5M!}i$Kg02o;S5Ng02o[S5OQ!sL&Q!sG'Q5Ng030?S5PQ1Eg030jS5Q!u6$MO2S5Rg031MS5SQ!s<%4dO2S5TO4Q2LO7Q!sx9Q!ss$Q5TQ!s^,sO2S5U!s^&O7g0324!sb,NO2S5Vg032Vf0f2g033HS5Wg033bS5Xg034BS5YO2S5ZQ1DQ!s9%bf0f!|Z$YO3dg035N!u/%f1O3O4S5[i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!xv,4d!xo%4d!}:'0i297__arith!sT$9!xp&CO1f0O6i2:3Xw1!xD$:f0O1!y=4!z,,!y=%!s6&Q5EQ5F!xY$Q!xa&Q!x\&Q!xW&Q5K!w,9!wD@R!wD,!tI'2S5\!x%I\!sc$!wv,Q5VQ5[!vf%!vZ%!vQ3!t2+Q!$-t-!v[&!vP7!vI,n20010!s#$211000!s'$i2;1H!sK$;!vn%b!~T5!#3k2@!u[%]!#4B4A!sU7A!sU%^Q!~64C!sU7D!uU$!x+&M!x#~5SQ5R!woIR!wo0S5_!wrHM!wm&M!}O&`!wk4EO1f1O6i2<2_!wL%<!ww&1f0O2!wy-12!s/&!wr,!x?9!x:-!#:k5!#=h6>!#=h9>!#=h6>!#=h/!#:f6!t17?!t1:?!t17?!t1-Q5A!yJ2@!t1'!y8&\!~9~!~9,\O2S5a!yCIa!~4U!t,$!s4%\!~,9A!~,3!#=K6!w%7@!w%7@!w%/!#=`5!so7A!so7A!so+Q!#=L7!so$!wp%2f!wp~!wp+2fO2S5c!wpIc!wpT2f!~2%2f!#6tI!vd3B!vd7B!vd,!sU2C!sU7C!sU&!#B02D!#B00D!#8i,!sf0D!s{'!w_%3J!w_~!w_+3JO2S5d!w_Id!w_T3J!uq%3J!w_9E!w_4!v03!vp$!#E2%s!v0__!uSBU!uSN5`Q1cQ4s!uKJ!#8aB!sFy!zF3=!zF1=!zF+Q!#\%%!#vt'!#M2&!#>D$!{b,F!s>'!#~$2!#:K$!$Id,5@!v?$!so+3GO2S5e!#5/&!$IX8!#Ol&!s~$!$IX6!sG%!t4,!#=\%!#My+!tC,?!tC&O2fN!uS6@!uS:@!uS7@!uS3]!t6,@O!$L&0!t62A!t6:A!t67A!t63^!t6,A!t6+!v^>B!v^CB!v^=C!v^1C!t>+!#Ur$!#e:%!uQ-B!uQ:B!uQ7B!uQ2!so/C!so:C!so7C!so+!u~>D!u~CD!u~=E!u~1E!u~6!u2-E!u2:F!u27F!u2GG!u2CG!u2/Eg035mS5fQ5Gg036MS5gg0379S5h!sD%7b!s-%8K!u+$!$1<%2g038lS5i!t5$!&?E$O2O3Q!s8&hO2S5jO3g039US5kO2!#6v&O3!#6x&g03:AS5lQ1Ef1O2S5m!#7&&g03:_S5n!#:9Sg03;CS5o!vR$4O2S5pg03;fS5q!#J3+g03<MS5rQ2K!#;G`p!#JW's!sVBp!#;w,GO2!s^+tO7S5uO8!#8z:i2=4__x!#Rx$!&:U$DQ1Ef0!#Mv%!z9&!v]%vQ1cf!z+'S5w!z/%pB112=f0!xl&IO1f3O2!#9f$i2>3_H!#8W$>!#Kn$i2?1E!s1$?!#KsF!tQ'e!#3H0c!~B-!#3|CC!zpCC!zp0!#=W4!yN+Q!yI;!xRW!#J@$eO2S5x!x]0Q5tO7Q!yV+!x,>!w}-!vE&f0!v=$f0!v5'!wm:EO1f2!wm'!w`%!w[&!#=eB!w{<!#4W2!#;s$5e!#v%%Q1_!&9b,!&B}%p+03=!#Eh-22!sa,!s;,5!s;1!#4a$u!sS,!sH1!$0Q0!#?G$w!s}64;!s}9!sS+!sH1a!s}0!#6b$z!sP'!$1n7!sd'!$>U$!sn'c!s5,!&dd,!tg+2R!sF-!tO0!u:2!v<+!t'/d!s5,Q1f!#9601N!sO0!s5+!{r&!sn-!s$9!#o5R!%K[%3!%K[:3Dp+03Cp!}~$3!sP&!#o53!%K[-3!%K['3!%K[L!yo/@!yo7A!yo:A!yo+A!yoBA!yo7A!yo:A!xF+A!yoBA!yo@A!yo+A!yo1A!yoB!tO4!u:2!yo1A!yo1A!yo<A!yo1A!yo2A!yo>!wW2B!wW:B!wW+B!wWBB!wW7B!wW:B!v-+B!wWBB!wW@B!wW+B!wW1B!wWB!tO4!u:2!wW1B!wW1B!wW<B!wW1B!wW2B!wW;!~FS!%Q/%3!%Q/:3Hp+03Gp+03!%Q/$3!%Q/53!%Q/-3!%Q/'3F!~FS!y6$D!yX:E!yX+E!yXBE!yX7E!yX:E!x/+E!yXBE!yX@E!yX+E!yX1E!yXB!tO4!u:2!yX1E!yX1E!yX<E!yX1E!yX2E!yX<!w@5F!w@+F!w@BF!w@7F!w@:F!uo+F!w@BF!w@@F!w@+F!w@1F!w@B!tO4!u:2!w@1F!w@1F!w@<F!w@1F!w@2F!w@9!}pS!%Vc%3!%Vc:3Lp+03Kp+03!%Vc$3!%Vc53!%Vc-3!%Vc'3J!$LsQ!yA+H!yA+H!yABI!yA7I!yA:I!wp+I!yABI!yA@I!yA+I!yA1I!yAB!tO4!u:2!yA1I!yA1I!yA<I!yA1I!yA2I!yA:!vi2J!vi7J!vi:J!u@+J!viBJ!vi@J!vi+J!vi1J!viB!tO4!u:2!vi1J!vi1J!vi<J!vi1J!vi2J!vi7!}&S!%\/%3!%\/:3Pp+03!|Z$!%\/$3!%\/53!%\/-3!%\/'3N!#;tQ!vV%L!xj7M!xj:M!wA+M!xjBM!xj@M!xj+M!xj1M!xjB!tO4w!t}1!xj1M!xj1M!xj<M!xj1M!xj2M!xj8!vR2N!vR:N!u%+N!vRBN!vR@N!vR+N!vR1N!vRB!tO4w!t}1!vR1N!vR1N!vR<N!vR1N!vR2N!vR5!|<S!%aC%3!%aC:3Tp+03Sp+03!%aC$3!%aC53!%aC-3!%aC'3R!|<R!v`%P!xS:Q!w&+Q!xSBQ!xS@Q!xS+Q!xS1Q!xSB!tO4w!s2-!xS4Q!xS1Q!xS<Q!xS1Q!xS2Q!xS6!v;5R!tj+R!v;BR!v;@R!v;+R!v;1R!v;B!tO4w!s2-!v;4R!v;1R!v;<R!v;1R!v;2R!v;3!{fS!%f_%3!%f_:3Xp+03Wp+03V!{f%!%f\53!%f\-3!%f\'3V!#C$T!vU%T!vk+T!x<BU!x<@U!x<+U!x<1U!x<BU!tO+U!x<-U!x<:U!x<1U!x<<U!x<1U!x<2U!x<4!ud2V!ud@V!ud+V!ud1V!udBV!ud+V!ud-V!ud:V!ud1V!ud<V!ud1V!ud2V!ud1!zxSY!zx&X!zx;\p+03[p+03!'+;$3X!zx6\!zx/[!zx+Z!$poV3X!we@Y!we+Y!we1Y!weBY!we+Y!we-Y!we:Y!we1Y!we<Y!we1Y!we2Y!we2!uD2Z!uD+Z!uD1Z!uDB!%^$'!s_'w!s2-!uD4Z!uD1Z!uD<Z!uD1Z!uD2Z!uD/!z%S]!z%&\!z%;`p+03_p+03^!z%%\!z%6`!z%/_!z%+^!$ezR!vZ$\!wE+\!wE1\!wEB]!wE+]!wE-]!wE:]!wE1]!wE<]!wE1]!wE2]!wE0!ta2!%OA'3^!ta-^!ta:^!ta1^!ta<^!ta1^!ta2^!ta,!x~S!'$A%3!'$A:3dp+03cp+03!'$A$3!'$A53!'$A-3!'$A'3!'$AM!vb-`!vb+`!vb-`!vb:a!vb1a!vb<a!vb1a!vb2a!vb-!t45b!t41b!t4<b!t41b!t42b!t4'!wnS!&yv%3!&yv:3hp+03gp+03!&yv$3!&yv53!&yv-3!&yv'3f!}nR!v5+d!v51d!v5<e!v51e!v52e!v5'g03<o!s>,f!sw$!$=}D!$Tq@g03=VS5yQ!$J=,!$=f:d!$%G'1\!$=c,!tPa!$Km-fO2S5z!tVD!vZ%!sS${!tT'O5!w1,!v8%!vr&!vh-!%4m%gO!$4R%g03>=S5|Q1\!su&}!sY$!$L@&~Q5{!s7'!s[+S60!s/'1Q5bQ3Pg03>eS62!sm%f1O3pB0000i2@2Ha!y7$@S63!sS%!u4'gO2S64!$&2,@S65Q!tZ%!t|%!%5'$5~!yk0!%11'1M!uQ0k!y;%!sv+000!t>&!tf%!sL%lO1!tm,!tg%!td1[!sR0O2S66!s{-12@!}<'EQ5fQ5GQ5gQ5h!s5$iQ1EQ45O2S67!s:03tO2S68Q5jO3O3Q!$5z;?IS69!s]$lQ1Ef2O2S6:f1!s5&3O2O4S6;!$/iC!$6KTQ!$6F%!+as%2S6<Q5yQ!zG+S6=!$/l+!snF2!sn+>Q5yg03?gS6?!sG$aQ1=O3S6@!$Gd&8!t$,!$21P!$70EyQ6>!$Ht,!t6Y!}rE6<!}g'6=!t6/!u/`!v?'S6AO7S6BO8O8!$4-Bi2A4__x!#79$Ai2B4__x3!s4$B!zv,1df!~|%S6CQ1df3!}B&D!|D&1bQ5v!sL$f!$A-0f3O2S6E!sZ&!#7p'6EQ6D!}01!$5@-!s+$A!s+$Bf0Q66!|m,!#8>%lO1f5f6f7O6!$:L&C6__sat!$5m$Ci2D!s6%3!s6$Di2E!s6%4!s6$Ei2F!s6%5!s6$F!s+$;!#9\2f!#9\0fO!'s4+!~1:68!}~1iO2!}{AQ!}UF!$@c@@JS6F!xu&6>O3Q5q!yv-!{%C!zjF>!srKs!{/g!|'-S6GO7!{+G!z|%!zt4!#Y/%!$o3$f1O3Q6E!zV&!zG,1cf3f4!#8W2!zM>!#Dy$h!#Jj,!#E$%hO1fCfGfK!zS'!ye-w!#<:,c!s5,!#KU0!$ce%G!s+$!+tM%f0Q4uO3O!$Cm$5!uK'!'QF0!'RK+O1S6HQ1KQ4SO1S6IO3g03@mS6J!z\$H!v9%p-0f0g03AIS6Kg03AfS6L!s;$Q6KQ!s17!s-&3P!s<$Ki2G1pn0112G0003100!$?:'!sG%!sB/12G!s'$!sB$!s?Z5000300!sA,i2H1e!v2$HQ1mQ6If0O6Q!uD$BKQ6Kf0O2S6Mi2I2H!#@}$I!sT$;!vx+Q1G!vy&e!$MZ%j!$@c$eO6!sK-!s@'!sR&!wk;2N!wk46HQ2dO3Q!wB6!w,2!vu$!vm<!uw9!ur,2d!ur&Q6M!u`<!tn%!u`'k!u`%f!u`5k!$PV&1g03Bj!{>$!'`h,\p+03lQ!'r'&p+02MO6!&JJ'3hQ!'RE-2qO2S6NQ3u!$[^%l!'c]$3D6p+03i!t#3m!t#0N!t#/i!t#04fO2S6OQ48Q1O!s`$!t#&EC!wu$Q6N!t@&nO1f1!'eN,!sB%!'ik'!sJ'!sc$Fc!ux$Q6O!s|&o!sc3!sB$3i!sE,!s^$HCS6P!%Y~$40O1Q1^!#Ek%4q!s9&!#Ek-!s;%1!#Ek3!s>%2!#EkA!sL%3!#EkG!sR+O2S6Q!#Ek0g03HjS6!+'/-!ws$S!#Ga&!+<J,!s7%!sE$T!s4'r!tr1S6U!#HW&oO2S6V!#HS,o!u_+2p!#J0+W!s/'X!#HC0o!uO3S6Y!uR02pO2S6Z!uC/S6[!tL&1]O2S6\!tL,1]!w,,^O2S6]!tF'^!s/'_!tO01]!tO5`!v{1!sn$a!tO1b!tO&3XO2S6c!tO,3X!tO+3Y!uu,d!s/'e!tL03X!tL5f!tL03YO2S6g!tL1hQ5}Q61Q63Q!#M$'39O2S6i!tX-9!tX,:!tX,j!s/'k!tX19!tX5l!tX1:O2S6m!tX1nQ6R!{q&=!{q$!yW+!s;+O2Q6a!s;'Y!s>&!,%z'!{a16R!#3T2o!xu'!s=&O2S6pQ!zW+33!zW3q!#P0-!tN&!#P004>!#P084?!#P0F4@!#P0L4@!sx212@!uZ$!+D#/6r!tl'!+E<+6s!st'!sH$t!sH'{!ue3up+03;Q3PQ5bf3f0f1O2i2J1!#S[$JS6vQ5b!th6B!t5%w!sv$12Jf4Q5Wg03I[g03JA!sU$\!#@5$~eS6xO1S6y!vd0B!vd:C!t$%z!tx++03>!to&:!to%!tj'{Q5bQ!yi$!s5$|f;Q!t8%}Q6jp+03A!s^&?!s^1~!s^$4!s^&70f@!s^%71Q6!t>$D!s^&D!s^072!s^$g!s^'3fE!s^&4Q6dp+03G!s^&I!s^15!s^$a!s^'6fJ!s^&7Q6^p+03J!s^&N!s^18!s^$Z!s^'9fO!s^&:Q6Wp+03M!s^&T!s^1;!wz3!#8%$V!yd+12JfU!sr&<!sP&!sJ-!#9_5W!zH/!#\~dyQ!#T]+1Q1;O1O3S7=!#]-B6]!#\{&i2K7__sat8!#O%$Ki2L!s7&1!s7$Li2M2z!%82$Mi2N!sC%79!s7$Ni2O!s7&8!s7$O!sN'P!s=&!t@%Pi2Q!s7&!tW%Q!sN'R!s=&!#Ow$Ri2S!s7&!#P@$S!sN'T!s=&!#Pg$Ti2U!s7&!u,%U!sN'V!s=&!u3%Vi2W!s7&!uf%W!sN'X!s=%6!tn%Xi2Y!s7&!tn%Y!sN'Z!s=&!tn%Z!sC-Xi2[!sC&!ur%[i2\!s7&!v<%\!tA-V!tu-T!s+$!uQ%R!s+$!v,%P!s+$!va%Ni2]!wN&!u0%]!s+$L!s+$K!#wq%!#7r0!#A:$O2S7>!z9%7>!#8&%Q6P!#Ar$41!#f0+qO2S7?!#Ai/1O!#Ai52!{0-!#@]/!#AZ84!#AZM!#\j$7@!#7@2SQ6UQ6VQ6XQ6YQ6[Q6\Q6_Q6`Q6bQ6cQ6eQ6fQ6h!#9Y&!uA$AQ5~Q6T!tx&7?O2S7B!#7E%7C!s/'D!#9@0q!#<\37E!t}0!sn%F!tn/S7G!#>6/6iQ6kQ6lQ!#<t-@!#<t6@!#<t9B!x$+H!v~26oQ!#<81@!#<86A!wj/w!#<%CC!wjB!#9',!wX&rQ!#;$$>!sq$!#:j9E!x=%IO2S7J!#5t$Q!#:K1E!#:K9F!sa%K!#:K-A!t:${Q6|Q!#:#'D!s:$~Q70Q!#9['GQ3PQ!#9J$!wo$12JS7LQ74Q7C!#8c'75Q73Q77!#9W%M!s:$8Q76Q7:!#93%P!#8S%S!#8S-Q79fTQ6xO1!#8y%S!sL&Y!#8y0M!#8y8\!#8y/Z!#8y%N!|o0\!#8y9]!#8y~1:!#8y$O!#8yB7B!#8y+^!#4@%!#7B$^i2_!s7&!#7<$_!s+$M!#4W,]!s8-N!#54,!s8%!#5F$Q!s8-!#5d$S!s8-!#6&$U!s8-!#6H$W!s8-X!s+$Y!s8-!#7N/!s+$!uQ%!#78_!s+$!#7,/!s+$!ul%^!#792!#6m'!#3H$P!#79%P!s6$O2!#WE%1I!sP&2O1g03JbQ2q!x}%!#X5+!#d5$41O1f0!#X<+p+03k!t8,2!t8+Qg03K@!s=-2q!#83/2!#8363!zB-!#76/!#8385!#83M5!~9%R!#83[7AQ7DQ7EQ!#6vFA!#6v6A!#6v9C!#Ll9oQ6q!sy$O!sL'7?!sy,!s;'O2Q7F!x`3E!wN+S!vd3!#7k,B!#7k6C!#5r9DO!#L}FE!wY<7J!#7r8@!#7r>G!w|%T!#4j&!#7o2G!t{:H!s^%U!t~'S7Vp+03C!#64%;!#640WQ6|f<!#5l%X!#82%F!sR&@!sR1YQ70fA!sR&Z!#8J%I!sR&E!sR1[Q7LfF!sR&\!#8V%L!sR&J!sR1]Q73fK!sR&^!#8n%O!sR&O!sR1_Q76fP!sR&`!#9-%R!w'$;Q79Q7<!#8t%U!sf&Z!sf1a!#8t8^!#8t/[!t-&b!}X0^!#8t9_!w7%c!#8wl!%Ho'q!%/='!#Jg<T!#8l+`!#8[%!#GQ$`!#5m$!s+$M!#6,,L!s8-!#6K$N!s8-!#6i$P!s8-!#7/$R!s8-!#7M$T!s8-!#7k$V!s8-!#8a~!#8aK!s+$`O3!#fm/Np!#Hy%7Q!#fm%KcS7dg03LDS7eg03MLS7f!#d$%og03NRS7g!s\$g03OVS7!#u@$f!wj$W!s/'!#ZM&!s5&^!s50!+=V'!sD&5p!#:;%!s6%!+I:'!s5&w!sE14;!sU2N!s61!~X%!sV-!s62!+S='!s5&2!su2Jp!#9x$!s6'!#6J&3!#6J'i!sA-Z!sA'1^!#x$$1EO1O3!s$Ag03P3S7!%:]$Q:S7kp+04!tW$3O2g03RGS7lO4S7mO3S7ng03SKS7og03TSS7p!+Pr0!s%a48O1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7!~d$yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;Q2q!t\$hO1Q!uTJ!s`%<O1S8=O1S8>O1S8?O1S8@O1S8AO1S8BO1S8CO1S8DO1S8EO1S8FO1S8GO1S8HO4S8IQ5fQ!{N$U[S8Jg03VcS8Kg03WCg03X5Q8Hg03Y=S8LQ1LO1O2S8MQ8LQ1MO1O4S8N!sh%Q7oQ8;Q4fQ3i!u:&!t5%OO1S8PO4S8Q!sP&8JQ5Yg03ZEQ7pQ!tt%RQ!sJ%S!t^+[7S8Tg03\?S8U!sO$!vO$VQ4EQ1KQ2!s]$WO3S8XQ8UQ8;Q1eQ1KQ3cO1S8YO3S8ZO2S8[!tD'TQ!sP%7pQ!vV%\Q4bQ4]O3S8]O2S8^!u@-!t5$48!sS$!v~$_O4S8`Q5FQ7eO1O3S8aO3S8bO3S8cO3S8dO3S8eO3S8fg03]ES8g!#3<&!#p{3!|?%!s0'f4!#vN&!sB,!#}O'!s9$4!#EC$!#EA$!#Dm/!#o>$8h!#Dp24!#Dp-R!#@=0S8i!#Ds56!#@@4S8j!#Dv;6O!#fB3S8k!#Dvz!#TA'8l!#Dy/B!#Dy9D!#Dy7S8m!#D|2D!#5'&8n!#E#/D!#E#9F!sV+o!t&3p!#E&/!#fn$8q!#E,2D!w_/I!sj3r!#Dy5F!w_7s!#Xe0K!wP3t!#E/+A!#E/27UO2S8u!#TJ%8v!#D{2H!#D{9I!uI%!#Ww'S8xp!#U[&7WQ6|Q!#Dc'!#U[$YQ70Q!#DK'!#UO$[Q7LQ!#D3'!#UO$]Q73Q!#Cs'P!s:$_Q76Q!#C['S!#C[5V!s:$!#CJ,!#BT%!uK$yQ!#C71_!#C79`!{-/S8zQ1!%F~@!$10Bq!%FE-!$0}>S8{!~E+f0!~=%1!s>$|f0!~V&aO1O!#di$!#cI$!#CL~!#CL~!#CLs!}G$!#6++[Q1\g03^OS8}Q1eg03^lS8~!#6s&O1S90O2S91O2S9!$L?$_LS93!sj-9!s;$oS94!#V7,!sD'O2S95!yS$!sV-O2S9!'4I%!sC3!yw%!tZ$!%z|,97O2S98O2S99!tR$`ZS9:Q95Q96!s+$9g03aCS9;!s4$5Q5Wp-0Q95O2O3g03aiS9<!yJ$E!t=$Ef0i2a1x!yf$a!s9%!$:l$bNS9=!$?1$0O2O1i2b1y!sM$b!sS%S9>!#:$6Q5W!#9~/O2Q92Q98g03blS9?!tK'!s%/[!tW$!tR'!s19[!sS&!t,$g03cRS9@!t|+d5S9AQ1[!t|&4O2i2c1m!sc$ci2d1n!s1$dS9BQ1\Q1\!tu'\O2S9CQ91Q97Q!tl88}!tlE!sJ$!tl+Q!tg'Q9AQ8}!tb,!t]%!tX'D!xI$e!tX'eO2S9EQ90!x]'g03dYS9Fg03e>S9G!ta-~Q8~!tY:9G!sw&8~f0O!#Q`&aS9H!#>~+!&&v&!tG%!ys,IO<OBOBO<O6Q8hQ8iQ8jQ!#=$O!#:]$97!#XZ-!s4$!#64$98!#5}'9!#Wj%!#:L/97!#\s?!{_%K!#:E-!#>BPD!#\:6D!#>?9F!#>o&9L!#<R0!#>?2!#=g'9M!#>?/F!#>?9H!sV+N!#=S19O!#>?/!#kE$9P!#>?2F!#>?-T!sj3Q!#>?5H!#>?59R!sO&8u!#>7/9S!#>7+CQ!#\@=J!tm%!#\@'S9U!#>F2J!#>F9K!sa%V!x},Wp!#[o&!#>F1I!#>F5L!#>F5O!#>F%5bQ!y9$12JQ7^Q9Jp!#Zp'_Q73Q7`!#>c%U!#>O&6Q7<!#>c%X!s:$MQ79Q7N!#>c%[Q!#[@$_!#[@/9X!#[@8dO!#[@,S9Yf`!#[C$9Z!#?2/d!#?29e!#?2/9[Q1!%_2n!$QvG5x!$Im&9\!$Rrk!#ng'AO3!$U-'!%_{I5DQ1df0!#5y%!&4i%!$RF%!v[&!-9q$!#F@/=!#A9'fO1p+04YO!%e$'e!#]o%!t<%ei2f!s7&!tS%!&;U$M!#>l,!#oo-!#Af~!#Af~!#Afa!s+$!v8%eO4O3O6O8Q2:Q5HQ1BO1S9^Q9^Q1!$~K$@Q9^O1S9_g03e]S9!,-v%40!,s+$g03f]S9aQ!#^E$1Q!#^@j2O!#^@?!sE,!#^@$!sU-N!s61!#4U$!sV-!s62!#^@7!su-!#Sz&Q!#^@14!#n9&!#^=14!#^=QQ7jO3Q!#^3$3!sg%2Q7lO4S9bQ8;O2S9c!#fn$!,2x'O4g03gaQ9^f0O2S9!&Ih'g03hCS9ef0O1Q9aQ9bQ8H!%l;$i2g2bs!}D$gO2eQ!#cM+Q7mQ8IO4eQ7dQ7eQ7nQ8NQ8ep+03m!#dL+9a!sO$MO2!s1'!#[=%2!$Lu$!sw2N!sw1QQ8dQ!#XS-!$Ik+!#b&$if3!#@U&!#bB-!#Gc-8~Q!$h]$!s$&!zs$!zk/9_Q!z^3Q9cQ4f!v[%iO4Q!vJ,Q!vE1P!vE%!v?<Q!uF1SQ8cf0!v<4R!v<,P!v7:S!so1[Q8b!#C%Y!#AgF8lQ!#X6'8nQ8pQ8qQ8rQ8sQ!#Um6!#UV$!#Ty~!#TyL!#Te$8zp-!+{6&!#<,2!$ko$!$ke$!#pX$O4S9f!$a4^Q!$a/$6<!%y6&1O2S9gO3Q5Sg03i@S9h!x^$!#5=$p!#qF&VO2S9iO3S9j!&KO,3Q4O!#Q$$kO2S9lO3S9m!#=&'n!#=$&g03icS9o!te7g03jGS9p!sB7f4O6S9q!uGP8YO2S9r!uG$!sB&!u%+4EO2O3S9s!#=nK!s+$Ai2h4__p!$%4$h!wv,1cQ1uf!,Y8$S9tQ2RQ2Rf0!vL$Q!v1%uO2S9vQ3Df!&KF$uf2!tq$Q1uQ2Rf1!vx&w!,+@$9x!#>Y2!s+$!$b$$h!%Ep%uQ2WQ8WO2S9y!$X1/!#?\$zO2!$Lo,!$TB%!{V$O!$/b$!#YT~!#YT~!#YTz3D!vu&!#5/%!wW${!w$&|!s?-;O2S9}!#CH%!sZ'}!x=+9{!x3&~O2!#6_5[!#5n0^Q8aQ!~U9!~@E!|Y9!|6G9m!s/'iQ9lO3!|6&!$j^':0!||P2yO2S:1!sl%!~Y+O7S:2!#H]'!t{^!}o'8W!}o$:!~3-!tQ+4bO2S:4O3S:5!#bj'!u9N4]O2S:6!u9&!~yS!x1&!yZ,u!}I$V!~]$O2f1O2S:7!#30'!vN%8Q9uO2O2S:9!s`-w!z1%::!#3+$!uN%;!z$'f2!tx$Q!#3%:f0!,Gs,!~T,2gO!$;#$!t8'!{80\O2S:<!t9$!{8+:<!t7&!{,9^!{,1!#s''!#A3-!,'^0!s/+p+02=!&J,&!,=+'!,nI'!s8&!#rZ,!#>u~!#>u~!#>u~!#>u'Q8{Q8|f0!,/f+!#j[~!#j[~!#j[~`Q1Y!z'-!#H<048O1S:=O2S:>O2S:?O2Q93!sU,:?Q!#j@$3IQ1d!s>/O2S:@!#U5$!sB2!#j+/eO2S:AO2S:BO2S:CO2Q9:Q3IQ:@!s+$CQ9;Q3IQ3I!#iu%3IO2O3Q!#ip2!#dk&dQ9>!|f5!#Jv%!xv+2Q:?Q:BQ!#i9^!#hL'9CQ:>Q:A!#hA_!#gh'9EQ:=!s/$FQ!#gNKHQ48!sc%O<S:D!#fwa!~}S!#cm$:A!#gO-!s4$!#^Q$:B!#^B':E!#gO5:A!#gO?!y/%!$TR/Q9MQ9OQ9PQ9QQ9RQ!#cl6!#cF$!#bi,5bf9!$Ob/5bQ:!$P`%f:!$Ok$:Ep!#c+,6|Q7Z!#4n%!#c+'0Q7\!#4n%!#c+&7LQ7^!#4n%!#b{c9XQ9YQ9ZQ!#af~!#af9SQ!&[_'S:G!#af,6B!#`mMcf0!&\T$:H!#`m1g!#`e5!#;A,3b!#`d&!s+$e!s+$!#`N~!#`N>!#6o$\!s8-!#`N~!#`Ni!#XYC!#X8$VO2!#OP$1Q48!#Xa>_!#XaA`O4eg03jk!#@{$O2O6!s$/g03kLS:I!sZ/!$6<%IQ8fO3O4S:JeQ:Jg03lS!sk$f!u%+9bO3!sU'`!s/'!$6S&!$7-+!$81%Q!$8^+N!t3,!$6^'!s$/S:Kf0O4Q!tg'!t:$Q:KO4S:LeQ:Lg03maS:M!v2$>Q1ip+042Q2QO2S:N!-LT3!sD&YO2S:OQ2[O3S:P!sG6]O2S:QQ2_O3S:R!sG6`O2S:SQ2eO3S:T!sG51nO2S:U!x;$!#bK&5!#u0&:VO1O3S:W!s^6sO2S:XQ!-dN3!#_J%!-Z7$S:Y!sa6|O2S:Z!sa$N!sU'!sS$[!u760O2S:\!-[D4!t62]!sa64O2S:^!-X@$!t60_!sS68O2S:`!-XO$!sS0aQ3PO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2S:i!&0d%Q:MQ:PQ:i!#8x$:MQ:RQ:hp+03B!s4$TQ:gp+03>!s4$WQ:fp+03_!s4$YQ:e!#7a$:MQ:[Q:dp+03W!s4$]Q:cp+03S!s4$_Q:b!#9'$:MQ!tv$p+03NQ1mO4!s$5!uj,:NQ1pQ!#j}'2!#j}k!$Ha,!#j}6!sE,!#j}$!sU-N!s61!wI+Q!#j}-!sF-!#j}6!su-Jp!{,&!#j}15!#j}0:V!#jnV4!sp%!#jn%:jQ8V!-be2:O!w$&:jQ8;!sD4Q!sD-\!sD4S!sD-LQ2dO1S:k!sL4U!sL,!$FJ%OO1S:lO1S:m!sT4X!sT+g03n<S:nQ7pQ8?!$ID$8!''}$:o!s^4Z!tZ-R!sD4\!sD,!sw&E!sw&!$ke$:p!sY4^!u,08>O1S:q!sL4`!sL1CO1S:r!sL&3P!#kr'!s$-S:seQ:seg03oDQ:j!{?%5fQ4=Q1Eg040LS:tO2S:uQ!,rK$:tQ1\Q8VO4Q5fQ!s=0eQ8;!s=52\Q8\!sT6!$/U%:k!sB6lQ:m!s=6rQ:o!s=6{Q8R!s=6~Q:p!t]63Q:q!s=67Q:rO4Q5FQ:u!{?9S:vO3S:weQ:wQ:M!w>$!$&s$WO2S:xQ1d!,p@3!s%~!s%c2U!%G<+!%GB%:y!s93!sG3zO1S:{!sLA!s$CS:|O1S:}O2S:~O!%f}&6p!v^$!#6<&!sE$;0O2S;1!sH's!sH$^!sH02O2S;!%v/&!#R=14sO2S;4O2S;!+G~$!ww+5p!${\';6!s|$!s8'Q1KQ!u\$;7O2S;8O2S;9!sc0!#7J&O2S;:Q1d!#7[+!t`%;O2S;<!sY1w!t>-=!sZ$!s8'Q!t6%>O2S;?!s[0!#8;$!s[&@Q1d!s8,!s[&AO2S;B!t81N!s[-C!t8$N!uP-13Q:|!wJ$;DO2S;EO2S;F!v:19!sh-GQ!%d0&!sh%fO2S;HO2S;I!tz1!s[/J!tz$9!tz1KO2S;L!t81!-R^+;M!t7$1!vg0NO2S;O!sY12!t6-P!sZ$2!t61QO2S;R!v21Jp!$R5&S;SQ!$CV'6!#nE&;TO2S;U!s[1!#;B&6!$8e&;VO2S;WQ1dQ;V!y=$yO1S;XO2S;YO2S;Z!sg4Z!t5+^O2S;[O2S;\!sg$[!sg${O1S;]O2S;!sF$_!#Ai$;`O2S;aO2S;bO2S;cO2S;dO2S;!t{$!wJ$gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;mO2Q:MQ:xQ:~!$VS/!u{&n!$VS27O!$5N88O!$oy3S;o!$Vb59!$:h5;p!$Vb;9O!$Vb4;q!$VbzE!wH+!%>x&!s>+!$?I7GO!$Vb7;s!$?I2G!y2+!%?W&!s>+!$?I7I!sV+u!t&3v!$?I/!#>F$;wQ5~Q7V!sJ'x!$?%5I!w?7y!w?08w!w03z!#ZC+!%'o$!$?1,9!{M${!$;p%;|!$>z2KO!$>z8L!xA/S;}p!#h9'!#hM0!#h9$!#hM0MQ!#hM4PQ!#hM4SQ!#hM4VQ!#hM4Y!s:$!$rc9bO!$>I-;~!$VN2b!{r:c!uW0<0!#|I%!&vQ~!&vQ+!#rf%!%cO$!$$a,!s%>!-c@-!#<m/<1O2Q9iO3Q9lO3S<2!&wI0!$$m93O6S<3O7S<4!%nyIRQ5SQ9j!#tS&!#tQF!$$>'!wY%uQ1uQ<1!$$2,<5f0!#tX%<6!zp'w!#sj5hf0Q2t!$#:/f!#sd&!#ZX,!#n3~!#n3~!#n3n;nQ;oQ;pQ!#7$s;rQ!#63';tQ;vQ;wQ;xQ;yQ!#426!#3s$!#3A~!#3AL!~v%!~D$!~Gs<3!%uqXp!%8j3SO1O3S<7!}q+qO7O7S<8!}XI9jQ5y!#3U%:}O2S<9!}cPi2i4__p!#bs$i!vH,1bf!#I&$df0Q2pO2!-Bu$S<:Q1dQ9w!t;$!}h5!s+$if0Q2sQ1cQ<5!%_L,S<;!~&2!$2>~!$2>~!$2>~`O4Q:MQ;1Q;mQ:MQ6pQ;0!~>~!~>~!~>~!~>3!#=\~!#=\0!%Ce$!':[+<<Q!#<A$!&+<,s!}2IS<>!#;r,d!'kw&<?!#;b$@Q5v!|p5S<Af0Q35!#Sm'p+03d!#;]~!#;]~!#;]~!#;]~!#;]~!#;]~!#;]~!#;]\!&'c'9gO3S<BQ5yQ!#;X'S<C!#;['D!#F5Ip!sh$!#;P&S<E!#F8I!#;K;Q1uf0!$G^$<F!%qV$<G!#;Y&H!#}#$!#<m$I!#;[=34Q2~!}o2!#;J~!#;J~!#;J~!#;J&3Q;lQ:MQ6sQ;2!~'~!~'~!~'~!~'0Q<>Q<Af0Q2}!#e5'p+03e!#8h~!#8h~!#8h~!#8h~!#8h~!#8h~!#8h~!#8he:1O3S<J!#8h1K!#8h'L!#8h'!#8;j2yO2S<!&&k%<N!#8;&OQ!#81?2|Q2u!}82!#81~!#81~!#81~!#81&5Q;kQ:MQ3IQ;4!#LU~!#LU~!#LU~!#LU}sQ<3!$y}-!#K}KP!#K}+5Df1O2!#Kp9Qf0Q3K!$?;/`!#:-~!#:-~!#:-~!#:-~!#:-~!#:-~!#:-1!#:'r!$Gw/!#JkE!'z8+!#izPf1Q!$HG$df!$$[$!#i\73I!|3~!|3~!|3~!|36!#9%%9Q;j!s/$6Q;8f_!#CQ~!#CQ~!#CQ~!#CQ2!s%8Q1E!s%<!&e]88O2!s717O2S<R!&Zw&7Q5jO3S<SO3S<T!&Zn3S<U!$xx2!s+4!$y,%f4!&ev%!t/$VO4S<Wf9!$yK+f9Q!&fS-5O2S<Xf3!$yl,<YO4S<Zf1!t3>9!se&8O2S<[O4S<\f2!sJ26!sJ&9O2S<]O4!tJ$!t5+O4S<^!#bDzS!&fx+2!%Z/$!#Fu&_!#x/:;O6S<`O7S<a!&]m_!#HE%!tM%zO2S<bQ5p!&^w$!s<%4MO2S<!+8`+!&_&c<b!srK!vmb4U!vh-d!vh;<O6S<eO7S<f!t_Z!t#:=O6S<g!s[R>O6S<h!s[R?O6S<i!v7A<c!#t?3R!}b%!#~2'7!&lV~y!w[&3a!w[-k!uH;@O6S<lO7S<m!t_~!t_$19!t_-n!t_;AO6S<oO7S<p!t_w!$']%!t_%x!t_-q!t_;BO6S<rO7S<s!|V~!|V$15!t_-t!t_;CO6S<uO7S<v!#BMOQQ1EQ;7!t1-w!&i]$O8S<x!s/'y!&ioPi2j4__x4!s4$ji2k4__x5!s4$ki2l4__x!+>5$li2m4__x7!s4$mi2n4__x!sx%ni2o4__x!+#>$o!#VK-i2p4__p!$x]$pi2q4__p!t<%qi2r4__p!t<%ri2s4__p!t<%si2t4__p!t<%ti2u4__p!t<%ui2v4__p!t<%v!#=eY!$?x&!#;1$z!#:l${Q1!%nD$uf8f1O2f6O!%1j$M!sF%|Q1bQ<|f=O2Q1bf?Q1bf@Q1bfAQ1df9!,;R,!#tn+!s_$}fCO2S<~!sf$}fEO2S=!'-F&<5f9O2fGO2S=1!t/&IO2S=2!s{%;7!$;\0!s+AS=3!s;2!%#F'!s+$B!s+$j!s+$k!s+$l!s+$!&SE$n!s+$o!#Z`-!s+$p!s+$q!s+$!/DZ$s!s+$t!s+$!%jy$vf0!ui$Op!%PA$!&x=$=4Q2tQ2}Q35Q38Q37Q36Q1c!%Ph+!+B$$=!',++4!'4F&S=6!s8-!$FQ$bO1!sa-!'Cb&!%5D,!%%w2!t^-!$L<$bO1fmp!/]<&Rp!/L@%!'8l$dp+03ep+03fp+04VO!#HB$!#K<~!#K<~!#K<~Q;<Q;i!s/$:Q;;!#nJ~!#nJ~!#nJ~!#nJ53A!$Rw'p!'?t%B!#nJ~!#nJ~!#nJ~!#nJ~!#nJ~!#nJ~!#nJ0!#;5Q!#Qw:6O2S=7Q<S!#QS4=8!#QS=!#Oj$4O2S=9f:!#P11:Q<]O4S=:O4!sB+!#QD$!s\$!tB$;O4O4!#QC1!sf'!#Q%2:!s_&:O2O4O4S=<!s}+!tG4[O4S==!tE,Vf:!#QT-O4O4!#^bZ_Q<e!#Ioy!#NF$_O2S=>!#E#+2vO2S=?!#Om'!si?=?!s^-!w$$!':Z'!#QCf=!'1G&S=A!#Gn~Q1EQ3F!#Fc+=BQ<g!w;\!#P0<!#vbH=@O3!#v_/!uR^!wV+Q<i!#PQH!#O:D!#M{D!#LdD!#KM,<E!#Jp&!s$,!#JjL!s+$j!s+$k!s+$l!s+$!%zw$!%zr$oi2w5__x1!$Z3$w!s+$!#yn&B012p!s+$q!s+$r!s+$!%`_$t!s+$u!#5QY!#G{$:!#He%cf8f9O2Q1cf9f6O2O2Q!#IP'!0sB$f@!#{=+4!sR$!0::$!sI$A!#IX%<~Q=0Q=1Q!#Hw&!$I6/!s+S!#HtZw!s+$!#HzMf0Q!#Hb/@Q3=Q=5Q!#H;/4!s0,;!#HE5a!#HEN!#@~&fmfup+01B!#HA'bp!#HA~!#HA~!#HA~!#HA>?Q;h!s/$=Q;>fW!#lW~!#lW~!#lW~!#lWc!#kZ3!#jR3!#@5:9Q!#j-'!s`&\f9Q!#@x$!#?\D!#hohpQ=>!#hd-1QO2S=C!#gpI!#=rD!#f{[!#f`<!#=;<!#f&B=CQ5yQ!#eo'S=D!#<G1!#^V$S=E!#:jv!s+$!#:[NB!#]F]!#]2-1f8!#]2%!#[3~!#[3@S=F!#9@2?Q3>!#9C7!#99dw!#ZX'f}!#9:~!#9:~!#9:~!#9:NBQ;g!s/$@Q;AfS!#9:~!#9:~!#9:~!#9:G!#SxY7sO2Q!#~J5!#Sr=<Wf:Q!#SS%<Y!#S<,!#Rf,==f:!#9aK!#6m9=A!#R?^<_!#Nh^!#ohCSQ!#RgO!#;9'!#R\a!#<E$=>!#~''!#<:K!vE;dQ<h!sd]i!s@<l!s@<oQ!#;_3!tDRkQ<r!sd]nQ<u!sd]!#x$;DO6!s|]!#wE;E!s|0!#vb+!#Rr|!s+$!#RiTB012vi2x5__p!#SV%x!#4]_!#ui'7O2S=Gf:O2S=H!s=,!s6$I!1QD'cf2!#SY$cf:f7!#uK$!#@0&:f3O2f8!%Gm$=If!%jG$fBQ1bfCQ1bfDQ1df:!#v/7!t5$JfF!s:%=Jf!%_L%!#v%$:O2fJ!sA&IfL!$>F$:!#u{Q!#T0~!#T0D!s+$v!s+$x!#Az@1c!#A1+!'f4,!#TW7!sO,!#BDZ!#C-'fjfmfu!#BH$!#BC=!#?[$!#BC~!#BC~!#BC~Q;FQ;f!s/$CQ;E!#ur~!#ur~!#ur~!#ur-PQ<Q!#~{%N!{5+!%;K,!%9R%!sD,fl!$RR~!$RR~!$RR~!$RR~!$RR~!$RR~!$RR~<3Q6A!#?h-!$7'KD!#oF'!$RZT!&Ut$!'~O%df1!st$!#:c3h!+f0+!|C'!|O0k!$Rn~!$Rn~!$Rn~!$Rn'IQ;e!s/$GQ;H!#7d~!#7d~!#7d~!#7d5!#[9-fm!#7F~!#7F~!#7F~!#7F~!#7F~!#7F~!#7F~<3!#79G!+><'=K!#7s,=K!#7AZ!+9#$6C!#7:=!#@e,S=L!|F~!|F~!|F~!|F4!#7=%LQ;d!s/$JQ;K!#c>~!#c>~!#c>~!#c>A!#UP;!#c/1!$b^'=7!+>FB!#c23!#uh04Q=;O4f8!s=28Q<VO4!s?$!#cV/!#v]@8Q<[!$7e$Mf8!$7:-!$76\!#[J9:O6O7S=N!#cRv!$6f%!%[_'<`!#c$a!$2|%?!#buI!#wg\k!$6H_n!#c}_qQ<i!#`{^<l!sd/s!#`_~!#`SI!#`/PbQ=Gf8O2S=!%qq$cf7f1O!#_g$<zQ1bQ<z!$VU%!#_,%!sS$Pf?!#^j%PfA!#_,-!sD$QfC!$4D%zfE!so$!#^u~!#^u'!#^iG!#^W1=5Q!+j0&!#^K2!#ybC!#^;H!#<r+!$3m2!#^73G!y3$!$N2~!$N2~!$N2~!$N2~!$N2~!$N2~!$N2?!#=/J<T!#x}O!#;e,!#<R2=M!#<}5!#y/J!#;Y[<`!#x0G!#w[5!$12$!#7G~!#7G9B!$1&,B!#pk]=OQ1bf:Q1cf1!$D]%!#6q$!#pW$f>!$g1-df8!#o{1=PfB!s0+D!s0&Q!#p,&<z!#p,$df8!#ojZ!#7gy!s+$!#oRJ!+{M&!#o:0!#8'3!#o?Z!#8&2!#o;=J!yn$!#N>~!#N>~!#N>~Q;OQ;c!s/$MQ;N!$f/~!$f/~!$f/~!$f/6<!&6?'p+03c!$f/~!$f/~!$f/~!$f/~!$f/~!$f/~!$f/_!$eP?=9!#>/%!#>XG!#?9%V!#Sx0!#>j~Q=B!#RsH!#?P9e!#TEW!$Lm'!$Le%yO2S=R!$`Lg!&2w$LO2S=SQ5SQ=!-T;'<g!$6Uch!#T@_i!#T@_l!#T@_o!$5}-E!#T>~!#T>GB!$aVW=OQ=HQ1bf<!#T$&uf2f7!$a$,1cQ1Lf7O2f=!$4X27O2S=T!#TQ'T!#TQ07O2!#TN&=GfE!#Cl$7!$a\T!#Cf~!$aD3;Q36!$O#4!%&OZ!#<#%!%&N$!%&D=!#T?~!#T?~!#T?~!#C;&RQ;b!s/$PQ;Qfc!$a%~!$a%~!$a%~!$a%n!%KCD!$`6j<b!$Jo$!%Ii4!%<sR!#6BE!$]CYQ!$[+4!%7&&!#3'2!%5t'!#35\!%7H&!%6^,N!%6^~!%6^~!%6^~!%6^IUQ;a!s/$SQ;T!$?j~!$?j~!$?j~!$?j9J!z}+eO2!s5,p+04W!$/>~!$/>~!$/>~!$/>~!$/>~!$/>~!$/>~<3Q!'nk/9\!$-iT!'mp$df!{K%!#EB3!$>},!{e'!{q~!{q~!{q~!{q9!#6z%ZQ;`!s/$WQ;Y!#6z~!#6z~!#6z~!#6z9Y!#>N,7?O2S=U!'%Z$=Ufb!$?;~!$?;~!$?;~!$?;~!$?;~!$?;~!$?;~!$?;H!+mo'!#YX-!$P,KX!$P,b!+k'%!$P,$X!#8-?=UO2S=V!|n~!|n~!|n~!|n,!#7x%_Q3P!s/$\Q;^!#7x~!#7x~!#7x~!#7x<Z!#Gw'^O2S=W!'~;$=Wfc!#7x~!#7x~!#7x~!#7x~!#7x~!#7x~!#7x~!#7xI=!#7x^]!$a#c^!#7x,]!#7x@W!|k~!|k~!|k~!|k/O4!'Jq9!s$/Q1!'3:+g041TS=X!'K#%3!'K#k!+5H,!'K#6!sE,!'9X+!'K#-!s6,!#_k$!sV-!s62!'K#7!su-!'6v'!s6%;V!s/'[Q!'JpU!uR$6!'Jp&=YQ89O2S=Z!z}$Q=ZQ:!/mJ'!w%'Q=XQ=YQ8:O2S=[!sO&[!sO><O2S=\!sO&\!sO>=O2S=!,ST%=]!/7E,!sO3>O2S=^!sO&^!%{n$!sO8?O2S=_!sO&_!tI>@O2S=`!sO&`!sx>AO2S=a!sO&a!sO>BO2S=b!sO&b!$m]$!sO8CO2S=c!sO&c!-#t-!sO2DO2S=d!sO&d!tI>EO2S=e!sO&e!ul>FO2S=!,}%%=f!sx>GO2S=g!sO&gQ!3X^,!sO2OO2S=h!sO&h!#GD$!sO7:lO2S=i!sO&i!#6s$2!'Mx9!s$/S=jeQ=jeg042!sp$!'N#$9GQ1!um$kQ4>!'n%%89Q:}O4S=lQ5fQ!s@0:!s@&m!s@4<!s@&n!s@4=Q4sO4S=o!s@4>Q;7O4S=p!s@4?!st&q!s@4@!sZ&r!s@4A!s@&s!s@4BQ;DO4S=t!s@4CQ1fO4S=u!s@4D!st&v!s@4E!tj&w!s@4F!sZ&x!s@4GQ1eO4S=y!s@4OQ;XO4S=z!s@3:lQ;]O4S={Q5FQ=kO1S=|!#4QBS=}O2S=~eQ=~Q1mQ3PeQ3Peg043!'\&&4!#8%k5!#8%@5!#8%15!#8%15!#8%15!#8%15!#8%@5!#8%17!s6,!#YV&7!+H%97O!+H%\6!sg%!#8G$Q=|O2S>0eQ>0Q:Mg044jS>1!'gw%4!w8&5!w8l6!w8A6!w826!w826!w826!w826!w8A6!w828!w858!w8:8!w8^7!sg%!#<Y%>2Q4>g0462S>3Q5XQ8ZQ8KO4S>4O4S>5Q1bQ!wH-!sU$Q!sP&]!sP&6O4S>7!sP?X!sP&8O4S>9!szA5YO4S>:O4S>;!sP?!,#5&23O3S><!s^&=O4S>>!'N<$>?O2S>@O2S>A!'M]$!#8I$9zO2S>B!s4$!+?n,!+;W$gO2!'M~/8O1O2S>C!'M~29!'E29:O!'M~4>D!'M~5;!'Ie5>E!'M~;;O!'M~4>F!#OPq!'M~'G!#T#&>G!tZ'!s>'!'M~7I!sV+!,SU1S>I!#PH%!'N%'!'MQ'>J!sm'!s>'!'N%7K!sV&!t#3K!'M~/!,A<$>L!+fI2!-t#+MQ9!+fI2>M!'NF5K!w_7N!sO&;{!wH1O!#R^+F!#R^%!+fI7M!tm%P!tO$12JS>QQ!'NM1MO!'NM8N!sa%!,+O'S>Sp!+&/'!#Sa0L!#Sa5O!#Sa5R!#Sa5U!#Sa5X!#Sa5[!#Sa%9YQ7bQ9[!#Sa[<!-;?J!-0k$!$BJ'xO3S>!/xN&S>U!&ieI>V!tx&<@!wf'u!#ty%S>WO2S>X!#S#4S>Y!'6e4!'KD~!'KD~!'KD~12`S>ZQ>CQ>DQ>EQ!#4IO!#4=-!#4U-!#4I->GQ!#3Q'>JQ>KQ>LQ>MQ>NQ!};7!|m%!|8FLQ7Z!{|&!|8+!+3U,!|8r!|;]!'5JI!'6B+!+VJ&@!#\3PB!&|=0<H!#;m$f!#;f,!|55!s+$!'518fO4S>!tC%!#\C~!#\C~!#\C}!#8y'uQ9aQ>2!+T\$>!+p~$S>]O2S>^!#@7%>\!wI,O2eg0478S>_!s\$ZO2eQ5Xp-0g048=S>`!#A]%>4O3g048ZS>a!#A~,g049^S>b!sL-S>cO4Q!sv%>cO2n!/R|'0101eQ>5eQ:MQ>7Q>A!#B&+1!3CQ,4bO2S>dO2S>e!#B;&!sB+]!u0&S>f!#3+Y!#@OF!#3+z!#<>~!#<>~!#<>E:!xj$g!#<>'h!#<>Ji!#<>7!xs%jO2S>k!#<>6l!':;4g!#<>~!#<>~!#<>~2`S>m!#<>~!#<>~!#<>~!#<>iL!#<>Q!+_Q&!-V;+>n!#<AYO!#<A'!#5l,o!#<D=!'9D4gO4S>!0>A$!#<D~!#<D~!#<D~!#<D3\O2S>q!#4K%rO!+ak&>q!wI,O2S>se!#;G%8]!#<?'Q!#<:+6O3Q!#<5/Q!#<0+6O3S>t!#<0+t!#<057!#<0$9Q>@!#<0+4F!t]%9y!#V{$!#;c~!#;c~!#;c~!#;ce!'uAPs!#|hV!'tu+x!#|[9!'tu1h!$-I~!$-I~!$-I~2`!#;<~!#;<~!#;<~!#;<i!'sUI:!#PIg:Q1cQ::!#PBB2sQ!'rq1h!'MB~!'MB~!'MB~!#:y:VO2S>u!+\%$!#:v'uQ8W!#P9+!#:s&X!#:s68!#:s=8O3S>v!#:s+v!#:s59!#:s$;Q>?Q!+G1$>eQ>f!#|]%c!,kF%2S>wQ!0XE%4:;S>x!t@+1pQ>dO1S>y!+^7$5YO3S>z!#;Q[!~f~!~f~!~fW!~cY!$:1:<!s@<KQ<3!$9{0!sO9>hQ>n!+2>T<?!s+$Nf!%|`%bQ>kQ>o!#<2:|!#PK~!#PK~!#PK~!#PK2!}J$wQ>z!#D~~!#D~~!#D~~!#D~+!|M5!%3v$!|R,!#;m?4Q5SQ:6!$vJ'!{\9Q>wf!-1%%!wc%!wo-!zc~!zc~!zcjg04;;S>{!#9s+dQ48Q!#XF~!#XF~!#XF~!#XF~!#XF<>g!#vm%|!#D>[S>}!#XI4Q>j!$u?%!#DI=S>~Q!#X2~!#X2~!#X2~2`Q94g04<JS?0!,mJ'48!#D+%!/A;&eO2S?1Q9<!$:_%?0Q8~Q1cg04<dS?2!,n+39I!,-/,!#9,~!#9,~!#9,~!#9,j!0tI%x!#9,B?1!#9,~!#9,~!#9,~!#Lv$!435&>dQ4A!4qj&?3!$/g$?3Q1uQ>dQ:=O2S?!/3z$+02Of1g04=FS?5!se31O2S?6O2S?7!sh$6Q?4O2S?!|d$bQ!s<+!s~%!,iD&S?9Q9:Q?7Q?8!sJ4!,7|,eO1S?:O2S?;O2Q9=Q?7O1!,;5@?6Q?6!,;%%!tg%<Q?4Q?;!,:~9u!,:0D!sJ$!z?$!,{K31u!,{K9?=Q>dQ>d!sZ&>dO2Q:=Q?:Q:D!,:-$f0O4Q?9!$;;/;O!vn$>!$;;2<!$;;9=!$;;5??!$;;5>!$6Z5?!-Wo<>!$;;5?A!$;;zJ!$:c&?B!tZ'!s>'!$;;7LO!+b;7?C!$;82L!$;8&?D!sj'!s>'!$;87N!$;88?E!$;8/!,x1$?F!$;82L!wk-!$9g%!sj-G!$;85N!w\7H!w\0>!-\;1S?I!#89+IQ!$;@=PO!+`3-?!-W}3P!$;=9Q!xj/S?K!#8z+!#960O!#965R!#965U!#965X!#965[!#965^!#96%!+bd7g!uW1LQ!+bd1g!|C:h!uW1M!~;'!#:91!,dgE!%V_U>gQ!/Mt/!#D{@<Q5yQ>|!$iD5!tI96G!swG<J!sw+!%EPH!#6&&!v~%uf0!#ro$?Nf!w$%f1Q1uQ?N!#As%O!#W5&1cf1f2O2S?PQ1df2Q:8!#3]1!%RL%f0!#9E%`O2S?!4?3+f^!#WL~!#WL~!#WL~2`i2y3Hx!#@s$yO2i2z2H!-:I$!1>[$aO8!$j8&>s!s+$!#a{%Q!#av1rO1g04=mS?RQ2RQ4]!,Z{$1!#b,%!#d4%!#cl/8]O4!#d<4:!#d<=:O3S?S!#d<'?S!#d<5!&NB$>>Q!$}O$1bQ!$P7423!#eq'!zJ'e!s;$S?T!uU89zO1S?UQ3u!#dM&?V!#dM~!#dM~!#dM~!#dM~!#dM=C!#dMJU!$,BI!,h3%!y$$W!$Be2!#e5ZG!#e5,X!#5W%!zJ0!#eD734!$L%~!$L%~!$L%~!$L%2Q:MQ?TQ?V!#S=~!#S=~!#S=~!#S=kxQ5SQ?W!#S=CT!#S=~!#S=~!#S=~2`Q!#e?,9zQ3uQ!$Sw~!$Sw~!$Sw~!$Sw~!$Sw<>TQ=SO3S?X!#e?\?Y!$S}4Q>WQ1L!#e?B?ZQ!$Si~!$Si~!$Si~2`Q94Q!#e:,3u!#e:1LO2S?[!#e:4Q!#e583uQ1L!-:m&!sb$\!#e@~!#e@~!#e@~!#e@r=S!#9%C[!#e@~!#e@~!#e@~!#e@09zQ!#e609zQ8~!4N<$?]O2S?!#]a$+02Nf1Q!#e9'9z!#cF%_!#e/&^O2S?`!#e/%_!#dc+9z!{|$O2O2S?aQ9:Q?_Q?`!sJ4!#cX,LO1S?bO2S?c!#e/%_!#e/H?<Q?^Q?c!#d|_?=Q9zQ9z!#e#&zO2Q?]Q?b!,x6Q!~v%?\O<!#e%-aQ?>Q??Q?@Q!#c:s?BQ!#bE'?DQ?EQ?FQ?GQ?HQ!#`#6!#_\$!#_&~!#_&L!#^_$!#^,~!#^,6T!#^,S?X!#^,rB!#^,c!#]n$d!#^,0d!#:&%!%:k'!#]|&9t!#]|;?!4u_+!#]r~!#]r~!#]r~!u~+y!#p]%!#]e31bQ!$k_-!#[Y1!#[N9>]O1Q!#]x$23!#t3$!#]x>><!#]x6=!#]x==O3S?f!#]x+f!#]x5>e!%KR/g04>M!st/!%?o$!sw$O2S?gQ>4Q5fQ?gQ>6!s/'8!s/':!s/'=Q5FQ?g!%3Q-S?hO4S?ieQ?ig04?Vp,2fxQ2<g04@bS?jQ87Q5fQ5XQ8K!s/&5Y!~o$X!sn%S?kQ5fQ1@Q:tO1g04AnS?lQ8HO1!s>-Q?lQ8P!s95_O1Q5F!s9'!th'S?mQ:vQ=}Q?hp+046!%6R&!%8V]!%;2,!%8V6!sE,!%8V$!sU-N!s61!#o`$!sV-!s62!%8V7!su-Jp!%3`$!s6'!#sW&9!%8V99!%8VQS?nQ7j!%8W%8!sh%2Q7lQ2D!0LT$45Q2Fg04C3Q8LQ1!4n?4!4XG3!4_5$!,QT7?oO1S?pQ5fQ:tQ7p!#H^$!s4%:k!s/&8V!sF-t!sF+7pQ3u!s4/!%@/&!s4&6!s407!s4+8;!t/'o!sF,7r!sF,_!sF'q!s8'\!s8'r!s/'!u%-7x!t7/7y!so,!s]47pQ7|!sT0}!s40~!us,q!s=,81!sy,R!tO684!sk/8!u|08!u|087!s408O!|M$!|J$3!s$aS?qQ5fg04D<S?rg04EBS?s!%<n%3u!,rW'?rQ?sQ!/<b%8!yX'!4a?'!s/2!s%/:!y[;O1S?t!#6d$FQ?r!#3^&uQ3gQ:l!ug%=kQ!%Mr'!%Ma'!%MP'!%M?'!%M-'!%Lu'!%Ld'!%LS'!%LB'!%L1'!%Kx'!%Kg'!%KV'!%KE'!%K4'={!s/&!%K='3hQ;D!v<%!s=0!#QS%!sB8i!s=9t!s=9u!s=845!s=96!s=97!s=98!s=87q!s=9r!s=9s!s=9!uE97!uE97v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!y#982!s=93!s=94!s=9!y#98!y#98!y#98!y#&!%S@D!s$cQ5fQ>3Q8Z!s/']!s/'X!s83><Q5FQ>3!~z'v!sh,!#A?$>3O2S?wQ!%JZ$!sj%8]!uT%!s=3ZO!#3p$w!st%Q?v!sn&!s%%:tQ1EO2S?xQ9GO2S?yQ:tO2S?zQ4>Q!s4$!s/$xQ9GQ4>!sV%!/K0$O4!$^]$8_!tH&!sYA;Q4fO4!-p+$8P!sYJ2qO4!-t<+Q8H!uD&z!#8R'9S?{Q:KQ5WQ4=g04FHS?|Q5H!-=$$2S?}!t$$!s9+Q!sU$O4S?~O2Q1DQ?}g04GQQ2<Q!#D0%YQ?kQ?mg04HRQ2D!#B|$g04I^S@0Q1EQ?nO2Q?hO5Q!->8&8Q?~O3dQ5ZQ5WQ1>Q1pQ2DO1S@1O2f4f!0dA&L!0f'+1bg04J>S@2!%U]%7!%U]k!%T#,!#D,6!sE,!#D,$!sU-N!s61!#D,$!sV-!s62!#D,7!su-Jp!%PO$Q!#D,1:!#D,9:!%U]]!ti$:!%U]&@3g04KCQ?{O1S@4f0!-3S%7Q16O1S@5!$fz'LGS@6f0g04MNg04NVQ:vg04O^O2Q@4O2O2Q8KO3S@!3LK$>Q1if!,lT$@8!->j%9f1O2O!++t+!4o/$g04PaS@9!#L:%6Q@3Q?{O4!0kX347!#F&%6!0kX%!s@%f0!-5I%!uB$Qe!uB&:O2O1g04RgS@;Q@3!s_$g04Sn!sG&<O3!sn$!#O&$O2i2{1RpB012{!0mC-1bQ!z9+8!z9l9!z9A9!z929!z929!z929!z929!z9A9!z92;!z95;!z9:;!z9^:!sg%!z9'=Q!z/,@5Q!yO+!yF+:!yF8Q!yA+7Q@=!yA:8!yA&7!yA:=Q!y7%Q@;Q@=!ss&!y$3!x{%!0s>Q4;!tI&:!sr$S@>!0sA44>p+04!tE$<O3!sS&!0sA24>!0sA,4=!0sA&4<O!0sAK!z|1:!z|l;!z|A;!z|2;!z|2;!z|2;!z|2;!z|A;!z|2=!z|5=!z|:=!z|^!z1$=!z|+?!z|C<!z|B9Q@?!z|:!2^%%49!z|:?!z|/?!ss&!z|3!xj0;!xjl<!xjA<!xj2<!xj2<!xj2<!xj2<!xjA<!xj2>!xj5>!xj:>!xj^!}a$>!xj+@Q@4f1!xj51if3!#;9$A!xs&=!xsB:Q@@!xs/@>!x\+1!x\'@!x\/@!s\&!x\1!#4RR?!yw&>!#4R%B!#4R5Bp+04Ap+04@!#4R$>!#4R5B!#4R-A!#4R'@O!#4RJ!z`+=!z`l>!z`A>!z`2>!z`2>!z`2>!z`2>!z`A>!z`2@!z`5@!z`:@!z`^!~d$@!%vN&@4f3!z]86!z]%C!z]&@!z]B=!wc&>!wcl?!wcA?!wc2?!wc2?!wc2?!wc2?!wcA?!wc2A!wc5A!wc:A!wc^!}k$A!#3E'D!#8E9>!}L&=!#8E04!~g'D!~g/D!sP%!~g3!xa57!xa%E!xa&A!xaB>!xa&?!xal@!xaA@!xa2@!xa2@!xa2@!xa2@!xaA@!xa2B!xa5B!xa17H!xRWA!sp%!xR'F!#7|/B!x;+5!x;'F!x;/F!w@%!x;0!#7zRC!yT&B!#7z%G!#7z5!t6$!sL$D!#7z$B!#7z5F!#7z-E!#7z'DO!#7zK!z?19!#{=$!z<$C!z<BA!z<&B!z<lC!z<AC!z<2C!z<2C!z<2C!z<2C!z<AC!z<2E!s6+7S!s?'!#3h&E!#3h]!~l$E!z<+H!#3h9B!y:&A!#3h08!zS'H!zS/H!sP%!zS1!ws/B!ws&C!wslD!wsAD!ws2D!ws2D!ws2D!ws2D!wsAD!ws2F!s6+8o!s/&9L!wdW!w:$F!wd+I!~z0G!wM+9!wM'I!wM/I!w1%!wM-!~xSG!xd&F!~x&J!~x6!ug$!t9$H!~x%F!~x6J!~x/I!~x+HO!~xL!yQ'D!yQ&E!yQlF!yQAF!yQ2F!yQ2F!yQ2F!yQ2F!yQAF!yQ2!$$x&EQ9N!s?'!~F'H!~F^G!sg%!#Cm%!~C9F!x]&E!~C1<!yt&!w?%F!w?lG!w?AG!w?2G!w?2G!w?2G!w?2G!w?AG!w?2I!s6+;u!s/&>!#=fWH!st%!}j'K!}I/K!v}%!}I0!~'%J!w5+=Q1pQ?oO1S@Lg04U1S@MQ@!#<O%>yg04V3S@NQ48Q?tO2S@OO3Q?UQ@NQ3uQ2dO2S@P!t-+S@Q!$?_'!t99!xH+G!xHlH!xHAH!xH2H!xH2H!xH2H!xH2H!xHAH!xH2J!s6,!#C?&J!#Hz9J!|p^I!sg%!xf'RQ?p!xf+R!x+%?u!xf3!}4-H!}4&G!}41>Q@LQ!xp+GQ>yQ!x`+!xU,!#AN$!/1l$@Qg04W0S@SQ17!2UD$7f1O!3#4'7f2O1f1!#\r$D!vu$Af3f2O2!s/%1O2O3S@T!sz%!sI,2f1!sI%2f0O2!sc&7f3O1!sA$!tR&S@UQ@T!sB&4O1!t$$!sB&g04WN!#8>%3f0!2RM/!s-%0i2|2b!#8H$|i2}2b!/\;$}!s+$dS@VQ!uM4@UpB112|!s+$}!s+$dS@Wf0Q1=Q1jQ1=Q?o!6Y^$@XQ@!$T>&?oO!+Zj&!5m$$@X!uU$!s1$LO2O!-;k';S@Y!#El&!su,Q2l!s2%O2dO3Q@LO3S@ZQ5CQ1!wz$1>!xR5J!xR&I!xR1@f0!xQ,I!xQ'S@[!xT2i2~1!00z$~f1Q@Xf0O6!t35!29u%4H!t31?Q@X!t4,H!y_:Q@[Q1CQ@Mf0!s@+1C!#=P%!6kr$Q10g04X!62t'p+04Pp+04!sJ%p+04LQ2!s8$HfVO9Q!75X$!#>n%Pf0!sM$O!y-$g04YI!so/Qf1!sq$!#>w%QQ2NO2S@\f3Q1eQ@Pf0!%3>/QO1O2S@]!%3>2R!%%y9S!%3>5@^!%3>5T!%-`5@_!%3>;T!%3>5@`!%3>z`!#4U%S@!%3%'!s>'!%3>7bO!%3>7@b!%3>2b!%3>&@c!sj'!s>'!%3>$=V!sh1d!%3#/a!wT%eQ5~Q=L!%0q5c!wE7f!%3#5d!wE7g!wE6!sU+!wE5h!$R5+_Q!%36=f!%0]/@i!%362f!%369g!%0]/@jp+03b!$S25e!$S25h!$S25k!$S25n!$S2441!$S2444!$S2%!%3665=!w]%k!uZ,l!%3915=!|>95>!sa%m!u],nQ!$`/`R!%FIH6t!$r2~!$r2~!$r2~2`Q@]Q@^Q@_Q!#3es@aQ!~p+@cQ@dQ@eQ@fQ@gQ!|Z7!|7%!{]~!{]N!{7%!zZF!/k&\5x!$qg$@oQ!2rs+e!0j\,!$\SU!/jw%`O2!{{2!s[?!tO%9g!$[b+!|T=!/jS'1e!$[:$@p!u'$Q!%px%`!$[g$@qQ1cQ@pQ31!#xQ$!}2~!}2~!}2~!}2%!vm/8~Q@0Q1BQ@PO2O1S@rO2S@s!v}+!vr&s!vr+efWg04Zcf3!#Mi+3\p+04Q!1Sb'Q2NQ!6I4-!#AE'O3f3f0O4!'}H+!&Ux0R!$_y'!$z`~!$z`%<BQ!&ONj9t!&OGTR!%~'&!wS&!sB'g04\!$_<&eO9Q5Wg04]<S@tQ3np!#D[&Q5WQ@tQ3q!s84w!s84y!s8+OB!#FD+Q@\!w\,!#FB$^J!x6%!#GE$!#M}$Eg04_bS@u!#Gc%!sD%S@vO1Q@u!t$'3!sU/a=S@wQ!sH%w!sH8bYS@x!sH&x!sH8d5S@y!sH&y!sH3@tQ3{!sC%3{!sC640!sC%40!t&8eRS@z!t&&z!sH8fnS@!t/&@{!sH8hKS@|!sH&|!sH8idS@}!sH&}!sH-!#Ni$!sb&2P!$-,&!s$1!so+Q!w?+!745$S@~!w?+R!tA0Q@wQ!sC%w!sC7x!sC&x!sC7y!sC&y!sC3!w0&~!w0+R!w05~!w0+!s}3z!s}&z!sC7!s}&@{!sC7|!sC&|!sC7}!sC&}!sC-!vt+~!vt<!#g]RT!#Q7%!75H7p+04Wp+04Vp+04!6J-$4S!#gZ5!75W$f7!sM&!2@#O!xj+T!xj$!xg+T!xg4!sM%U!y9%A0!xt+U!xt4!sC%x!sC7y!sC&y!sC3!xt%!sC$!xt%U!xt4!sC$!xt%!s}3z!s}&z!sC7!s}&@{!sC7|!sC&|!sC7}!sC&}!sC-!xt'!s@$!xt:!vU5!7:8$SA1!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU51!vU+V!vU21!vU:!|ISX!|I&W!|I;[p+04Zp+04!6OQ$4W!|I6[!|I%;!sM&!|IQ!xK'X!|I+!xH$X!xH4!sM%Y!xr&2!xU+Y!xU52!xU+Y!xU52!xU+Y!xU52!xU+Y!xU52!xU+Y!xU52!xU+Y!xU52!xU+Y!xU52!xU+Y!xU22!xU;!v65Z!v6&3!v6+Z!v653!v6+Z!v653!v6+Z!v653!v6+Z!v653!v6+Z!v653!v6+Z!v653!v6+Z!v653!v6+Z!v623!v68!{cS\!{c&[!{c;_p+04^p+04]!{c%[!{c6_!{c%?!sM&!{cQ!x+'\!{c+!th%!x%4!sM%]!xS&4!x6+]!x654!x6+]!x654!x6+]!x654!x6+]!x654!x6+]!x654!x6+]!x654!x6+]!x624!x69!uo5^!uo&5!uo+^!uo55!uo+^!uo55!uo+^!uo55!uo+^!uo55!uo+^!uo55!uo+^!uo55!uo+^!uo25!uo6!z}S`!z}&_!z};cp+04bp+04a!z}%_!z}6c!z}%C!sM&!z}Q!we'`!z}+!wb$`!wb4!sM%a!x4&6!wo+a!wo56!wo+a!wo56!wo+a!wo56!wo+a!wo56!wo+a!wo56!wo+a!wo26!wo7!uP5b!uP&7!uP+b!uP57!uP+b!uP57!uP+b!uP57!uP+b!uP57!uP+b!uP57!uP+b!uP27!uP4!z?Sd!z?&c!z?;gp+04fp+04e!z?%c!z?6g!z?%G!sM&!z?M!wF/d!z?'!wC%d!wC4!sM%e!wm&8!wP+e!wP58!wP+e!wP58!wP+e!wP58!wP+e!wP58!wP+e!wP28!wP5!u15f!u1&9!u1+f!u159!u1+f!u159!u1+f!u159!u1+f!u159!u1+f!u129!u12!yYSh!yY&g!yY;kp+04jp+04i!yY%g!yY6k!yY%K!sM&!yYP!w#+h!yY'!v|%h!v|4!sM%i!wN&:!w1+i!w15:!w1+i!w15:!w1+i!w15:!w1+i!w12:!w13!tj5j!tj&;!tj+j!tj5;!tj+j!tj5;!tj+j!tj5;!tj+j!tj2;!tj0!xsSl!xs&k!xs;op+04np+04m!xs%k!xs6o!xs%O!sM&!#:gP!v`'l!#:g'!v]$l!v]4!sM%m!w/&<!vj+m!vj5<!vj+m!vj5<!vj+m!vj2<!vj1!tK5n!tK&=!tK+n!tK5=!tK+n!tK5=!tK+n!tK2=!tK-!x5R50!x5&o!x5:53p+052p+051!x5%o!x5553!x5%S!sM&!x5Q!vA&50!x5+{!s5$!v>4!sM%1!vh&>!vK'51!vK5>!vK'!sC'!vK+>!vK/!t+52!t+&?!t++2!t+5?!t++2!t+2?!t++!wOS4!wO%53!wO;7p+056p+055!wO$53!wO67!wO%W!sM&!wOQ!uz'4!wO+!uw$4!uw4!sM%5!vI&@!v++5!v+2@!v+,!se56!se&A!se+6!se2A!se&!viS!$v]%57!vi;;p+05:p+059!vi%7!vi6;!$2t$ABf[!sP&!vlQ!u^'8!vl+!u[$8!u[1!sJ%9!sJ'2PO3g04kA!uC%,1vQ!tO+fnf\p,1CfY!$8N%1i!t-&QO2!s6$DQ1>f0Q2XO!-fd$~SA!$67$Q1ifn!sN$ffQ2QQ5WQ5XQ@6!s2$fQ@5Q1n!s/'!7ZT&4MO!7oL%AD!sB312Q1qO1O1SAE!sJ&F!sJ03G!s=&G!s}4NO1SAH!sE&IQ5FQ@5O1SAJ!$A$+SAKO2O2SALO2O6!ud3Y!ud2[!ud,Mp+04L!ud&Y!ud%Y!ud-YQ!t$'N!t$%!$84+5!4RF$!$8105!&DI-!$/B%!$3['!$7w45>!1t}A!$/J+!$3F$!$7by5!$E9'!$7_,5!&Cw95!&Cw8!$7\15!&Ct&Q!$7Y,5!&Cq95!&Cq8!$7m-5K!w51!s;%L!$5\85MO!$7y3!$7v45N!1yCG!sR+O!$7s1!$-<'4!&D$>5!&D$/!$7m15!&C}95!&C}/!zc%!$/334!%cv54!%cv54!%cv54!%cv54!%cv54!&Cz>5!&Cz/!$7d2!&Cw95!&Cw/!$7^D!$/$[6IO2SAO!$0#+2dO2SAP!$/6GAPQ!'DL'AO!0$0+4IO1SAQO2!1>],!$/O;1!v/$6I!tH$Q1cQ2dQ1uQ6IQ!sh$!$/9~!$/9~!$/9~!$/9$!vW%4u!$`/$1cQ2NQ1uQ4u!vW$SARO2O2e!sM,1FQABO1SAS!sU%ASQ!sJ&O<!#>K+!#>92fo!8LW$g04lPO2SATf]!$Kd00!sG+m^SAUQ1F!#>&%!6Nf$O1O1O2!s[&!#A%+>Q1if0!#:`%4}!$NT&6Q4}O2dO3SAVO2Q1pQ4QQ1!8'5&O1SAWO3Q!%?J&Q@6f0!#;R/23!sp,23!$OF$!sF07!sF-7!sF/AVQ!#;t'!%?~$!tv&@8Q1ifq!$o+-i302rgpB1130O2O2i312R2pB0131!%>G1!vk1pQATf^!v^8Q!vY/=!vY/^!vYDO3SAXO2QAWO3SAY!v>824!s/'8!uh'X!uh3SAZ!uk0r!$qq2!ue%!u_%!#DoR!6NK%5!6NK:5@p+05?p+05!6NK$5!6NK55!6NK$SA[f`!sP&!%:xO!wU1rQAT!8#8'!wU>?!wU/`!wU-!w2%!vT2t!vT9!tM5sQATfa!tM11!tM0A[!tC&a!xr71Q!xd+!tU1AQ1ifu!tU7!w{S!4$A%5!4$A:5Dp+05Cp+05!4$A$5!4$A55!4$A$fd!sM&!wxJ!vK1uQATfc!vK13!wr6B!wr/c!vU74!vU;CQ1ifx!vU8!sf/5!sf;EQ1ify!sf5!w;S!3y6%5!3y6$SA\!w>6Hp+05Gp+05FO3SA]!sV&!wA4!3y<$SA^fh!sS+_O3SA`!#N5K!%,%$!uk:1if:!$~'%f|!uq5g04nkSAa!uvP!$d~%5G!z3;Kp+05Jp+05I!z3%G!up6!8Pf$fk!sM&SAb!z6Ef9QAa!tqG!$v^%5F!zO1;Q!8aB'!u&3!t}%!uU$!u&%!$vl55!$vl$fj!sM&O3f;!u#9fi!tw$!tn<!$ro%5!$ro1:Q2Gfj!tn8!ti%!uR$!tn%E!tn6I!tn%i!sM&O3f:fj!tn/!#4f&^O1SAcO1SAdQ:M!tn&A\!tW+9!}p'dO2f!5Da$SAe!tb,!{7'A`f9fiQAdO7SAfg04oE!sp2{QAT!sh&QAeQ@VQ!$gg02D!#;g%gQ@!1+v&2DO!$gg0Ag!$gg+1!$gg0Ah!{P'!su,!$gg%2D!$gg%1O3SAiQ6JQ1>QAgQ!$gg55Gf0p!yG5}!$m:-5F!$m:;012~Q@YQ@Z!t4&@X!t48HQAgp!|I+SAj!t8+~!$hx,5!$nK3SAk!t:1AhQAi!$j1&1!t:8I!uH%!$h{0p+01@!$h~-5H!uK@fnQAg!$j+,!u$/Q@XQ!tf+f0i323HmspB213!1#N$;Q@L!4Yo$!s3%1!s3,f5O6Q!0xP%EQAd!zW&3]QA_O1SAl!#D|$mO3Q1bg050L!z6%_f9fiO4SAn!s>%1W!sZ$]O1QAlO2SAog05!7\,$Q1wQ3~!sB$SApO1!s6'_O1O1!z}$fiO5SAqO2SAr!$Kb$1EQA!0Y^%AnQAr!tq$T!tI'i!#:H%V!s7-SAs!s:$!6IT$A_O2SAtg0544SAu!u&+O3SAvO2SAwO2ff!t,$sQAwg055BSAxp!$kn%QA_!w\&D!$nj'AyQ9zQ@PQ!sM0!sJ&dQ@Og056U!}L&!s@'p+05?!uG&4{QApO1!#[B3!+05$Az!#[E2I!#RR9J!#W64SA{!#[W5!+0D6A|!$lP:!#Xc$O!#W</SA}!#[lzW!$lP&A!ul'!s>+!#[o7Y!$lP8B!#[r3Y!$lP&B1Q!#[u-!3^U$!#[u4[!&xh8B2!#[x/X!wk$B3!#[{2YO!#Yj8Z!wk6B4!#[~5[!wk6B5!#\%;[!wk6B6!#\++V!#\+>!2_2+12JSB7!#\/2]!uC:^!tC/SB8p+04Y!#\25\!#\25_!#\25b!#\25e!#\25h!#\25k!#\2=64!uW19!#\5164!|a965!uW1:Q>iQ!'vU557O!'b<~!'b<~!'b<~`Q>eeQAzQA{QA|Q!#3:O!&^uFA~Q!~E+B1QB2QB3QB4QB5Q!{a7!{>%!zdF!&^u+!zd,!&^u+!zdh!zA%B:Q>}Q>~!'s~657!1_3~!1_3~!1_3~2`!}n$uQ>d!$hV,OO2!#7,$;!'x0$B<e!y{1rQ6!'77'!&LsS!1\Wp4ZO2O3SB=Q5SQ!1\>O:5Q5xO!1hD1zO3SB!3U4+!&L\O!1[b14ZO2SB?Q!1[X+Q:;!'JZ%!sG$1fO2SB@!#9^1!&LX+!%;#'!'h/,4?!#5q&i33!3QT$0pB2133i34!s6%1!s6$!{S%C!t`&4[!';F$1cQB;Q!1h_$!tM%A!#eI$:!#3^Y!#?rF!#3^z!#;D~!#;D%!#3^+VQ!+G6556!#:G~!#:G~!#:G~2`Q>B!#:G~!#:G~!#:G~!#:G-?YQ?Z!$tD656!#:G~!#:G~!#:G~!#:G'9zQ@rO2SBB!#::%C!#::1!y+$!#::Z!#:/9:0Q9n!&_3,!#:VV!#:@$!#9`$6<!']3$BD!#:NMBDQ=S!#:N$!#:@Z3DQ:7Q9v!5+Y%cQB?!1ng$1eO2SBE!#:G'B!&s+$Q!#:<>Z!#:<5>!#5f-3!s2$!#:$49z!#:$%BQ!#9u+:MQAtQAvg057!8X'$!#g|0Q!#gY'p+05>!,]C'M!&u'&Jp!#U:&!#U^&q!s83!#R@$!s8%!#;5~!#;5~!#;5~!#;5+!$'hAg0598!{iUAPQ5q!1+$,2Q12Q!9$u'B!/\5+O6!$&~<DQ1EQ2dQBFO3Q6!2N/%!$&r~!$&r~!$&r~2`!27s+2Ng059\!27e$4wQ2N!s/&AcO!2U=&g05;1QAcQAcO2!|T,z!}'$O1!&v^$I!5HD&!x?$!$'S%!51J$!5$%+!5tT$pB0125!|w~!|w~!|w~!|wP!%=c^!56$&!$5c,7O2SBG!#9jGBG!s^,!x>$!$5PI!5za&27!#83$27!x}&!$5M~!$5M~!$5M~!$5M+!vT'P!vT&P!vT&e!$Iv+!4v2$O1f=O!'e4&4~!#:o~!#:o~!#:o~!#:o5!%>+%!||[n!#;2g!&mf,!9=;'BH!s/'I!%I8,!#E=&!-d]82O6O8!tch!t]$!tQ,J!tQ5<3O8O!2rI@!%B/1b!#=9,IO3f!9q'%!s<-JO3f!#E&%!#gj%!%BC+1!#go&51p+06!1Ni$BKQ1c!s8,Q4!5:Y$1bQ!s@3!,<i$O!1w]-!#3q~!#3q~!#3qx!#>L+<?!#x+%!w5,!#ua$SBL!vs+5!4tE+!x51Ng05=V!sh%!sV34!5K5,O2eQ50Q2N!sF&HO1!s9&AcQ51QA^!s7$ODg05>kSBM!$1;%{!$>N%AE!$@o+AE!$$n%5eSBNO2SBO!%s=-5!%|xk5!%|x@5!%|x15!%|x15!%|x15!%|x15!%|x@5!%|x15!%sM,!#vK&H!%s=85!%}/]!#M~$!%}/&g05?ISBPQ?qQBN!|c$1Q!1u6&5F!#36$QfwQBNO!$-E$>QBQO2O!7+0$>QBOQBQO3Q!x@+|!x@'H!x@-H!x@-RO2SBS!x@0!%}yk!#8<$!x@=G!x@2G!x@2G!x@2G!x@2G!x@AG!x@2I!x@5I!x@:I!x@^H!sg%!&&I%!x;&R!x;,!1{[35!9b>%SBTfxQBR!xI,T!xI/SQBT!xI/}!$`_-!xI&3G!xI-UO2SBV!xI0!%}zk5!%}z@5!%}z15!%}z15!%}z15!%}z15!%}z@5!%}z15!%}z45!%}z95!%}z]!$:}$J!xI2U!}^-!v9'O1SBWfyQBU!x;,W!x;/VQBWO3Q:Mg05@Mp!:$O%SBXQ1bQ!$DV-<QAGO2SBY!t-,!9e?%SBZ!sP-tQ!2'^6!#9R$!sT%!2'1-!9~c%!st0\!tF3FO2SB]!#4-+!sP+^!sM0IO2SB_!{@9!tM-`O2SBaO2SBbO2SBcO2SBd!#:w%!$6R%bO1O!44R$SBe!t2,=!$Dd+!$$R&f!,AU%!tU,2QO2SBg!9V;4<!20b$Bh!20b$Bi!u]3DO2SBj!20_$Bk!sb3]O2SBl!sD&m!sD-oQ1p!|%+O1SBnO3SBo!sf3!um$p!21D$Bq!sD3gO2SBrQ2iO3SBs!sA0jO2SBtQ2kO3SBuO2SBvO2SBwO2SBxO2SByO2SBzO2!$kK'f~!u|&{QAC!$ka/H!$nG$!$n1$`QB{fvQ2QQ!$l3%Bgf3!$n9+8KO2SB|!s@$:MQBiQBz!t10!vl$}QAM!t13YO2Q!$lV$\QB}fvQ2YQ!$l<%Bhf3Q2YQ!s~-kQBy!s~/!wN%~!s6$D!$mV%_!$=w&SC0!#5O%B~!#5#/H!#5#kI!#5#@I!#5#1I!#5#1I!#5#1I!#5#1I!#5#@I!#5#1K!#5#4K!#5#9K!#5#]!t:&!&3{%C1!#5&%AD!#5&%2_fzQAD!#4s'2_O2SC!#4v,~!9W8$!x6%2_QC0QC!&N2%1@!sn$f0O6i351GpB2135QBjf3QAD!xy/mQBx!yy0]O2SC3QC0!yy3]O2QC0p+04XQC3fvQ2]!$sJ,]!$sJ%!z1%lf3Q2]!t6/oQBw!t6/1nO2SC4!z1/Bn!z1,5!z1&C!&XW&!v>+1n!v>&BnfzQ1n!#83+!sx$6!v>+C4!sx$!tC&BnQC5QC6!v>+1n!v>%!v9&1of3Q1n!u%/qQBv!v90`O2SC7!|40e!u%,8!vO3`O2QC8p+04TQC7fvQ2`!vO-`!vO0pf3Q2`!tL/sQBu!tL0gO2SC9!tL0i!tL,:!tL3gO2QC:p+04PQC9fvQ2g!tL-g!tL0rf3Q2g!tL'!tC/jO2SC;!tC0k!tC,<!tC3jO2QC<p+04OQC;fvQ2j!tC-j!tC0tf3Q2j!tC&!,p+1BXe!u{$dQBf!s/$ZQBc!#4`/GO!${5/!#=7'J!#;o$!$Kb%0QBYf3QAG!vx/[QBb!zI0sO2SC=!su2!#=f4J!#<?&!uu'>!uu21sO2QC>p+051QC=fvQ1s!uu,1s!uu/1tf3Q1s!tf/\QBa!tf0|O2SC?!tf3N!u]4SC@!tX3|O2QC@p+04mQC?fvQ1|!tX-|!tX0}f3Q1|!tX/^QB`!w40F!w459!w452QB]f3QAF!y`6AI!si4!#@A4!w$2f1QB_f3QAI!y<2QBef!0jt$<!'TR&!#CD1!#C:&Q3~QAbO1SC!:6='!#C=>Q!sM$!2;f1!#C8&Q!sj5!#C%&!sA-!s>%!#Br5!t&-!wB&2QBfO2O2eQ!$Oo&bf<O3ei364G24'pB2136i374G25!s4%7i384G18!s4%8!v,&:MQAoQAqg05AW!}A&NO2g05C1SCB!t&$!#Tw+!s06p!$ZJ$!$PW&!sYLp!$Ps/DF!s]1!sD$O3!#ow~!#ow~!#ow~!#ow,!%~nA!#o^?!2[9$!3V^HQ1EQ1cf0f!#bb&=f0!wr%64O!2jx~!2jx~!2jx~12`SCC!$N094J!$+#&!$Gh<4J!&%e'B<eg05EZSC!637$cQ3V!$?G-!1uI+!63[+c!#Gq+!sP-32O2O2SCE!sM-^!sM52z!sM%!2=<$c!#:m5!233$CG!s\/C!6$X$CHO2SCIO2QCDQCEQCIg05F4SCJQCFQCH!zrC!#wiV!{1$!,Jy'!sSA!+hq$!+J1,!{`Fb!#}@$?!%&J%?OQ<MO2!{q-!vd'!{p'QCFe!#I-%=QCC!$@_94I!xv+!$:?;4I!xv,CeQ!xq/!$28,!xqB!sP-!xq'K!xq6!sw/!xq$!sG&CG!sA/!xV%O2SCLO2QCJQCKQCL!xE}!6_$H!+/w$!'pI,!xEN!{&&?eQ<F!xE1Z!xE3K!xE%=!#<'%Afe!#?>&i394Hfr2pB0139i3:4G26'!s4$!6U_+1100!4gY$!s/$!$^Z%;i3;4Hms!sb%;!sTC!sL$1!sL712a!sL$212Hi3<3E11!sS$<i3=3E!05^$3=!s`+0!t\;>2E9!sR$>!sRE?2E!vr$3?!sRE@2E7!sR$@!sREA2E6!sR$A!v\EB2E5!sR$B!sREC2E4!sR$C!sRED2E3!sR$D!sREE2E!x-%E!sREF2E!w_%F!sR?2!sR$G3HM2pB213Gi3H3HM!$Q$$Hi3I2c!#CQ$Ii3J2!sK&Ji3K2!sJ&Kp!$p<,i3L4__rc!s:$L!tL$2i3M4Hinv!s4$M!tZ'1!u-<N3Hfr!sS$N!sSEO3H!:\/$3O!sSC!s+$2!{8EP4Hsok!u8$Pi3Q3Hfb!s3$Qi3R3Hv!s3%Ri3S5Hpin!$s3$Si3T4Hsc!$Tg$Ti3U3Hs!u|%Ui3V4Hne!vd%Vi3W6Hckr1!#U-$Wi3X4Hflr!s4$Xi3Y4C32!t2%Yi3Z4C16!s4%Zi3[3C!w/%3[i3\3C!sj&\i3]2NB!s2$]i3^2NH!s2$^i3_4Hput!s4$_!%+RQ3!9-e%3!9-e:3lp+03kp+03!9-e$3!9-e53!9-e-3!9-e'3!9-eIei3`7Rhold64!u<$`i3a5!s7$!xc$ai3b5Rbits!s5$b!~PEc5Routp!sU$c!sUEd4!sU$B013d!}%Ee3Rin!sS$e!sSEf3Rpl!sS$f!sSEg4Rl!&pz$3g!sTEh4Rpt!sT%h!sTEi3Rnh!sS$i!sSEj4Rhv!t%%j!sTEk4Rnx!sT%k!#44Dl:Xwbits_rng!x\$li3m9Xwrap!s9+mi3n3Xfg!sz$ni3o3Xbk!s3$o!x<Ep3Xh!yO%p!u2Eq4Xms!t6%q!sTEr4Xre!y?%r!sTEs3X!y?&s!sSEt6Xflag!{I%t!sV'!#5j<u5Xlive!sU$u!t,Ev6!w<%!sV$v!t,Ew5!wX$!sU$w!sU?!xC%x6Fdistb!sV$xi3y5Flen!s5%y!t<Ez6Fcode!tl%z!sVE{5Fwor!y$%{!sUE|5Fnex!w~%|!sUE}4Ffl!#>D$}!sTE~5Fsan!wO%~!sUD403F!y'%40!sSE14Fba!{2$41!sTE25Fjta!w;$42!sUE37Fm16224!sW$3!sWE46Fnlen!wl$44!sVE5!xs$!sU%5!sUE66Fflush!sV$6!sVE73Fsv!sS$7!z_D486Mmap_WpB2148i49!s6%P!s6$9i4:!s6%S!s6$:i4;!s6%Z!s6$;i4<!s6%f!s6$<i4=6Mleftc!s6$=i4>5Mou!s5&>i4?3Mfr!s3$?i4@3Mzs!s3$@i4A4Mo!#=C$4Ai4B4Minp!s4$Bi4C4Mwin!s4$Ci4D6M!{{&214Di4E5M!{[%214Ei4F5M!v|%214Fi4G3M!#?r$4Gi4H4Mrod!s4$Hi4I3CSb!s3$Ii4J5Csp47!s5$Ji4K3CP!v3%Ki4L3CI!s3%Li4M3CI!v=%Mi4N3CS!s@%Ni4O3CS!s@%Oi4P3CSI!s3$Pi4Q3CZ!sM%Qi4R3CZO!s3$Ri4S3CZ!sM%Si4T3CZ!w0%Ti4U3Cf!sZ%Ui4V3Cf!t%%Vi4W3Cf!sZ%Wi4X3Cf!sZ%Xi4Y3Cf!wa%Yi4Z3Co!sg%Zi4[3Co!sg%[i4\3Co!sg%\i4]3Co!sg%]i4^3Co!sg%^i4_7Cnofas!w\%_i4`6Chook!vz%`i4a5CTOT!yb$4ai4b6C!zg&214bi4c3CWB!s3$ci4d3CP!sP%di4e3CI!s3%ei4f2C!tN%fi4g3CZ!tu%gi4h3Cs!xr%hi4i4Cre!tX%ii4j2G!}U%ji4k2G3!s2$!#<S+!#;J:4l2G1!sR$l!|VEm2G8!sR$m!s~+!sR<n3G27!sS$n!sSEo2G2!sR$o!sR?!}V%p3G1!u`%pi4q3G1!s`%q!uaEr3G15!sS$!#=%D4s3G2!t$%!#=%D4t2G9!sR$t!sREu3G!#S$$4u!w8Ev2HF!sR$v!v7Ew4Hckr!sT$wi4x3Hw!s3%xi4y2RI!s2$yi4z2HJ!s2$zi4{2HX!s2${i4|3HRC!s3$|i4}2HM!s2$}i4~3H!#:S$4~i503Hw!wD$50i515Hmod!sB$51i521!sZ$5!#H}${i532r!u`$53i541c!s1$4i551s!s1$5o").
Qed.

  (** FHCRC clear: + 0x19ac straight to the crc32 call, the registers untouched *)
  Lemma hcrc_skip_call : forall s c r R M,
    cv_hd v = 0 -> Z.land (is_flags s mod 2 ^ 32) 512 = 0 ->
    LMEM v (mkW s c r) M -> LFIXa v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x19a0))) M s6u_rom) (mkst R1 (Z_to_bv 64 AddrU.f_crc32) M s6u_rom)
      /\ HCALL r R1.
  Proof.
    intros s c r R M Hhd Hf HM HF HV RI.
    open_ictx C. open_lmem HM. open_fixa HF. open_vars HV. open_rinv RI. unfold mapped in *.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_head_h _ _ _ _ Msc) as C48. rewrite Hhd in C48.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    l1sx_armP hca_pins ilS 12%nat [true; true] [RVal (EVar 45%nat); RVal (ELit 0)] (@nil (Z * expr)) [(45%nat, 2 ^ 32)] v r [is_flags s mod 2 ^ 32] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x19a0))) M s6u_rom) R1 HR1 Hfr Hms.
    5: l1sx_ob_sok.
    4: l1sx_ob_fb.
    3: u1sx_cut_vb.
    30: u1sx_go_vb.
    29: u1sx_go_vb.
    28: u1sx_go_vb.
    27: u1sx_go_vb.
    26: u1sx_go_vb.
    25: u1sx_go_vb.
    24: u1sx_go_vb.
    23: u1sx_go_vb.
    22: u1sx_go_vb.
    21: u1sx_go_vb.
    20: u1sx_go_vb.
    19: u1sx_go_vb.
    18: u1sx_go_vb.
    17: u1sx_go_vb.
    16: u1sx_go_vb.
    15: u1sx_go_vb.
    14: u1sx_go_vb.
    13: u1sx_go_vb.
    12: u1sx_go_vb.
    11: u1sx_go_vb.
    10: u1sx_go_vb.
    9: u1sx_go_vb.
    8: u1sx_go_vb.
    7: u1sx_go_vb.
    6: u1sx_go_vb.
    5: u1sx_go_vb.
    4: u1sx_go_vb.
    3: u1sx_go_vb.
    2: l1sx_ob_pins.
    1: l1sx_ob_sc.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "HSK LEFT" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (1%bv : reg) as A1. symex_reg HR1 (11%bv : reg) as A11.
    unfold HCALL. repeat match goal with |- _ /\ _ => split end;
      first [ exact A1 | rewrite A11; reflexivity | rewrite A1; reflexivity
            | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | match goal with |- ?G => idtac "HSK HCALL LEFT" G end ].
  Qed.
End HcrcBody.
End FXG.
