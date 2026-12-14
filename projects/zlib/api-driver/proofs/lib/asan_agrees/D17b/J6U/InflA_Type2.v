(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Type2 () := KReplay.lz_vm "#&`CI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3J6U8InflCtx63icv00!sqV8ZlibSpec6zmodel<InflateState=i!s3%_state!t-u5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vtX!yo54ictx!t<45Logic2or!s@;eq!s@/!vp4Z00C!xbr7is_mode!s~s4TYPE!s{s6TYPEDOC!whg5ENTRYK!tpr2iw01!umf;!s{&InvC5pinvc!ukicv_NI!sqmO!sqlWN!sqh7cv_TOT!|m93and!~>kLMEM!}DX!sr6RETC!sph2LX!snh8LREG_arm!#4T9x00I8!t6T6CatSim6msteps!v[^D6U6Segs6u8s6u_segsC!t]U8PropExec4mkstC!#91?7Z_to_bv!#;4=Z02!uGf7s6u_rom!x5iarm_post!#4?mArms:arm_!#71[!#:,Avar_16!uvicv_flush!}]iLFI!|mi5LVARS!vYs3w_s!sztBAD!|i`getrK!#BtC!#D1,!#3n,4True01C9!tNT2E1:SymEx2Expr2zw!}n@3!xCh6ic_ret!vLV5Hoare6ret_ok!#<?kR0!#5%@4BvWf!t<iic_spC56Stdlib6ZArith6BinInt1Z2le!sB<3add!~IiIMG6_TOP!sth9INF_FRAME!suh;INF_SCRATCH!xNl!w8@t!w8=pow!sC<6modulo!|<@1!yJlZP!v'l!sqj4ic_S!spicv!spj5ic_I0!vHl!sqkic_P!tdmP!tdmWB!tdl!sqj8ic!#?mm7ic_TOT0!tilhooks!vRlfa!sqm!#:=h6cv_opq!srh9ic_nofastI!#@@<!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!}fld_fZ!#FEX6SymAux3se!#>,<3sub!tyoS!ssoI!ssoP!sso!xMoZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelow!suh6lm_ro!#PqdRod6:rod6_clear!tjh5lm_s!#lE_3IS6;is6_scalarsK!#9YT3J6S8ISLayout7is_ptrs!#o$g!#\6/9iset_hea!#UDh5cv_h!sqi7lm_lens!#=5YMemRel5cellsK!#yQ:3nat!#z`-!sE7!w9g6ZIface7arr_get!x3s7is!vI%!w>kwork!tsw!s~Z!ts58lm_code!#e-s8is!t#\!#5<8winC!#uJ7not!~+v_wind!#7Ki5lm_in!w%uc_inpu!utt3w_c!w}lo!tnu6ir_!umyr!y_uc_outbuf!y_lz!|ai4izs6!tclf!#>ph7iframe!tfi7!z<%c!#;?_4cell!{#w!{~Y!#7h8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpW!y8us_wrap!s~s8is_wbit!#?{s4HEAD!vrh9live!$>Uw8is_flags!#^L<op!w9t5ir!#@0u6ir_r!#Hut6ic_msg!s}s;is_havedic!#5Kh5bk!$$~X!}+Dbac!s~t5FLAGS!#H178eq_ind_r!#OH;4list01I4!zr&9micromega:ZM!s1';!{/%!tz$!$K-=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$5?72eq01!w,=bool00K!sFA1!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$Wj&2!#7<tr_have!s~xold!s~w!#BAv7ir_nex!#>2f:!s~&Inv5LRNGq!szq4sinv!syrx!syi!$X&-4bcn!vlr4c!tutW3WCL!#>z75proj1!x}rS!x}vCINV!syrR!syuW!syt5CROSS!szq9!}f$_iff!#<7'5Lists4List2In!#=b<prod!#=b>!sF$!$BAh;saved_slots!$J%@;bv_unsigned!#NV;=pow_lt_mono_r!#:HH5!st<>pow_pos_nonneg!sN<:pow!sJ&!#<p?3!#<LD7!xsf!#qX-le!#P`s:ic_next!#Qcu;ic_avail!t&z!u,$!#j+u<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!u+wdata_type!#45^;InflArmLib6<pins_of_regs!#<576!#T1$!$B375False!$un>!$xP+0!t+89!sh$_in!#e2_4IS6h:is6_last_h!wAs7is!t$$!s~s4SYNC!t{wdmax!{?us_che!#[Ft8is!}E%!t#wwsiz!#dYww!#N3v!t#$!#L4i!y'4!#O4xs!#O4w9!$/7$gth!t$woffs!#gDt8is_extra!%1sr7codeptr!%,9t:!w,%c!#meu;is_dist!t&w!u,&!z7w!u,'!t&w8is_!w2x7is_n!#Fsu!u#$dis!#4=x!#]Kws!#[Ku4ARRB!tywsan!uyt6is_was!wxx!$DSX!s~34Prog3bl!#?/s=!$;C'_blk!$pY<eq_dec!#FP16Specif7sum!#lD$C;!tlT!#H11_Type2:!s2,8typedo_A!#8pr4ares!#8mg!%+{-8NEEDBITS!v%v4JREG!t~V!$%H5pc6_leave!vts2iw!$gXi:LREG!ts%K!xix1!zl~!$py_!#P{-9LMEM!#Px$!u{e!#[6%3arr!tnlRETC!tn[!sx88LX_step!$rqifl_guard!x[v<!x['_sim!#{Q9x!%2+93and01C!%>u[<!%>u$_tran!wAl?!%;h&_rebase!#X';sym!vnv>!%<7+_run!#y|E3!~xy2!#6chloop!vm$K!#9Zp5istop!#jvi6M!%28msame_block!zRl@!sz-_refl!t#k;!uo%!sz%!{3u@!{3-!#:c}3!#D?r!$cb$m!#N0u5CHECK!s|s:irset!#YGw!t%&hol!#sN<6shiftr!sF<4land!#=Ql6wrap32!{jkAsz!sw%_of_mod32!%E5c6!sy%!#>Lkmod64_nz!#uhD6!#<W+!#z^$7ListDef6Forall02I!%$C[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!#|i:3app!t/c6NoVal!#7pk4famA!ukdF0'K!x5i5K!{Rc4e!$:F$!t^i1!$@bA2K!%nG?5Instr;branch_!sx&!uXi;!snj<!snj1!$\G_<cell_read_a!%J8=mul!#8D<of_nat!%Ub^3rdn!%Tzded!$A4C1!%tn:?!s<26BvBase=bytes_le_to_Z!#6RB1!#5b_9scs!#5ch=!t^%!#},$v!y~j3!tdc7!#~i$kI!t^i!$QR69SatDivModCZ_mod!$2}%!$3+<!#;|1!$31E4!#NHE7!$6$<mod_pos_boun!#B#<;lt!z2$rans!$?B<!#@-d2vv!xDc8vb_goals!$:w;3nat!#>eZ!t6-f!t6&!zEdrg!so$!#A6_6region00K!slg!#3>`7flat_ok!#A5<snd!t0`6sok!t/@fst!#6WJ>Riscv!sE+8store_ok!xEc>symex_!su+!}\5;ZifyClasses;rew_iff_rev!$3`2Peano2le!#3h7!sk/5mkre!#;^34Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!$c08!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eap!%Kd<6to_na!#;5c8!~0&!~yd;!yZ&ou!$8]`!#I_-3ilS!tfc4RVal!#3p_9sym!&9%%!#G-j6!snj@!#I@F5aluop07!#7[`sentry!#7[b!sl&1I!wWj!#SH`3run!{^d!uH$!t]%!#83;6!$5e%!#:I_regs!#8;[!wG+!#pq$!ukb6reg_i!vZd7changed!sndsr_pi!%EC[!sn%5sr_i!#>&ainv!whc4s_pc!sh`9mem!#Lz^!v-+_log!#QPU7CatExec6wbytes!#PDRZ_to_le_!sc$!&BS=N0!%|xA5bv_eq!#:&j9land7_mod!%x5?_le!#e{l9!#e&%i!#<@k7land_m8!#fvkLMEM!#Dg%!%S4$!#OIE!%<W_4IS6h>is6_upd_mode_!%r__3IS68is6_SIZE!#pir!&Q$11!w=k6disp6u!su_!$$g+pc6_disp!stdRod67arm6_pc!u`k:RETC_oth!$Z2t6LENEXT!s}s4DIST!%/7;!#W=$!#=Y`!%W+$!sjX!#Dp-zalu!#c<<div!x2l!#u1$_di!#Y$V3J6S7InflMem>zalu_srl_sma!%GHt;is_self_!$@nX!us8<!#~\%store!$1R8or!%]\3!s@,!$8kv?!$#9-ast".

Module InflA_Type.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*           (    , ENGINE rows, text-local): E1/SymEx2Tac's symex with its side goals LEFT OPEN (the same normalisations,
   no symex_auto), so that the caller proves them one per sentence; the engine itself is unchanged. *)
Local Ltac symexS segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ unfold scs_denot;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        symex_cbn
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ cbn [pins_ok];
          repeat match goal with
                 | |- context [reg_of_nat (Z.to_nat ?z)] =>
                     let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                     change (reg_of_nat (Z.to_nat z)) with n
                 end;
          symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I
        | assert (Hvb : vb_goals EE vbx);
          [ cbn [vb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ cbn [fb_goals]; symex_cbn;
              repeat match goal with |- _ /\ _ => split end; try exact I;
              try (intros; symex_cbn; solve [auto | split; auto | lia])
            | assert (Hsok : rg_goals segs mem EE sok);
              [ cbn [rg_goals];
                repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
                unfold rg_goal; cbn [fst snd]; symex_cbn;
                repeat match goal with
                       | |- context [Z.to_nat ?e] =>
                           let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
                       end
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
Local Ltac arm_symexPS P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symexS s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symexS C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexPS arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Local Ltac st_eq :=
  first [ lazymatch goal with |- ?f ?l = ?f ?r => generalize r; clear; intros X; destruct X; reflexivity end
        | reflexivity ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition r_drop3 (r : iregs) : iregs := irset_bits (irset_hold r (ir_hold r / 2 ^ 3)) (ir_bits r - 3).

(* [comment removed for export] *)
Definition typedo_B (flush : Z) (w : iw) : ares unit :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let v := ir_hold r mod 2 ^ 1 in
  let t := (ir_hold r / 2 ^ 1) mod 2 ^ 2 in
  let s1 := iset_last s v in
  if t =? 0 then ARun tt (mkW (iset_mode s1 STORED) c (r_drop3 r))
  else if t =? 1 then
    (if flush =? Z_TREES then ALeave (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r))
     else ARun tt (mkW (iset_mode (fixedtables s1) LEN_) c (r_drop3 r)))
  else if t =? 2 then ARun tt (mkW (iset_mode s1 TABLE) c (r_drop3 r))
  else ARun tt (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_block_type) (r_drop3 r)).

(* [comment removed for export] *)
Lemma arm_TYPEDO_run : forall flush s c r s1 c1 r1,
  is_last s = 0 ->
  NEEDBITS 3 (mkW s c r) = ARun tt (mkW s1 c1 r1) ->
  3 <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = typedo_B flush (mkW s1 c1 r1).
Proof.
  intros flush s c r s1 c1 r1 Hlast HN Hb Hh.
  assert (E1 : wrap32 (ir_bits r1 - 1) = ir_bits r1 - 1) by (apply wrap32_id; lia).
  assert (E2 : wrap32 (ir_bits r1 - 1 - 2) = ir_bits r1 - 3) by (rewrite wrap32_id by lia; lia).
  assert (E3 : Z.shiftr (ir_hold r1 / 2 ^ 1) 2 = ir_hold r1 / 2 ^ 3).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. reflexivity. }
  assert (E4 : Z.shiftr (ir_hold r1) 1 = ir_hold r1 / 2 ^ 1) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (B1 : BITSv (ir_hold r1) 1 = ir_hold r1 mod 2 ^ 1) by (rewrite BITSv_land, Z.land_ones by lia; reflexivity).
  assert (B2 : BITSv (ir_hold r1 / 2 ^ 1) 2 = (ir_hold r1 / 2 ^ 1) mod 2 ^ 2) by (rewrite BITSv_land, Z.land_ones by (first [apply Z.div_pos; lia | lia]); reflexivity).
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN.
  mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. irnorm. rewrite E1, E4. mstep1 BITS_eq. irnorm. rewrite B1, B2.
  unfold typedo_B, r_drop3. irnorm.
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 0) eqn:T0.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 1) eqn:T1.
  { rewrite abind_run. rewrite abind_run. rewrite us_eq. cbv beta iota. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. cbn [iv_flush_exits ivar_16 andb].
    destruct (flush =? Z_TREES).
    - rewrite abind_run, DROPBITS_eq. cbv beta iota. rewrite aleave_eq. irnorm. rewrite E3, E2. reflexivity.
    - rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  destruct ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2 =? 2) eqn:T2.
  { rewrite abind_run. rewrite abind_run. rewrite set_mode_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity. }
  rewrite abind_run. rewrite abind_run. rewrite go_bad_eq. cbv beta iota. rewrite aret_eq. rewrite DROPBITS_eq. irnorm. rewrite E3, E2. reflexivity.
Qed.

Lemma arm_TYPEDO_leave : forall flush s c r w1,
  is_last s = 0 -> NEEDBITS 3 (mkW s c r) = ALeave w1 ->
  arm_TYPEDO ivar_16 flush (mkW s c r) = ALeave w1.
Proof.
  intros flush s c r w1 Hlast HN.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite Hlast. cbn [Z.eqb negb].
  rewrite abind_run, HN. reflexivity.
Qed.

Lemma arm_TYPEDO_last : forall flush s c r,
  is_last s <> 0 ->
  arm_TYPEDO ivar_16 flush (mkW s c r)
  = ARun tt (mkW (iset_mode s CHECK) c
                 (irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7)))).
Proof.
  intros flush s c r Hlast.
  unfold arm_TYPEDO. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) Hlast). cbn [negb].
  mstep1 BYTEBITS_eq. rewrite set_mode_eq. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NEEDBITS3_eq : forall s c r,
  0 <= ir_bits r < 64 ->
  NEEDBITS 3 (mkW s c r)
  = if ir_bits r <? 3 then
      (if ir_have r =? 0 then ALeave (mkW s c r) else ARun tt (mkW s c (pullr c r)))
    else ARun tt (mkW s c r).
Proof.
  intros s c r Hb. unfold NEEDBITS. rewrite NEEDBITS_k_S.
  destruct (ir_bits r <? 3) eqn:E; [|reflexivity]. destruct (ir_have r =? 0); [reflexivity|].
  apply NEEDBITS_k_done. unfold pullr. cbn [ir_bits]. apply Z.ltb_lt in E. rewrite wrap32_id by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilT : cfg := ilSx [(addr! (AddrU.f_inflate + 0x64c))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ArmTYPE.

  (* [comment removed for export] *)
  Definition JREG (v : icv) (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    LFIX v R /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 26 = zw (cv_I0 v + ir_next r).

  (* [comment removed for export] *)
  Lemma typedo_A : forall v s c r R M,
    ictx v -> ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> is_last s = 0 ->
    exists R1,
      match NEEDBITS 3 (mkW s c r) with
      | ARun _ w1 =>
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom)
          /\ JREG v w1 R1 /\ 3 <= ir_bits (w_r w1) /\ RINV (cv_NI v) (cv_NO v) (w_r w1)
          /\ w_s w1 = s /\ w_c w1 = c /\ ir_put (w_r w1) = ir_put r /\ ir_left (w_r w1) = ir_left r
          /\ ir_out (w_r w1) = ir_out r /\ ir_in (w_r w1) = ir_in r /\ ir_ret (w_r w1) = ir_ret r
      | ALeave w1 =>
          msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
          /\ w1 = mkW s c r /\ LREG_leave v (mkW s c r) R1
      | ARet _ _ => False
      end.
  Proof.
    intros v s c r R M C HE HP Hlast. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    pose proof (is6_last_h _ _ _ _ Msc) as C12. rewrite Hlast in C12.
    rewrite NEEDBITS3_eq by exact Rbits.
    destruct (Z.ltb_spec (ir_bits r) 3) as [Hb3|Hb3].
    - destruct (Z.eq_dec (ir_have r) 0) as [Hh0|Hh0].
      + (* [comment removed for export] *)
        rewrite (proj2 (Z.eqb_eq _ _) Hh0).
        arm_symexS ilT 12%nat [true; false; false] [RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 35%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r [ir_ret r mod 2 ^ 64] NoVals F0
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        exists R1. split; [by_run Hms|]. split; [reflexivity|].
        symex_reg HR1 (27%bv : reg) as G26'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr. rewrite G26'. apply zw_neg_mod.
      + (* [comment removed for export] *)
        rewrite (proj2 (Z.eqb_neq _ _) Hh0).
        assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh0 Rnx0 Rhv0 Rnh; lia).
        pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
        pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
        arm_symexS ilT 20%nat [true; false; true; true] [RVal (ELit 0); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals
          (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        assert (Hh32 : 0 < ir_have r < 2 ^ 32) by (clear - Hh0 Rnx0 Rhv0 Rnh CI0; lia).
        rewrite (pullr_small' c r Hh32 ltac:(clear - Rbits Hb3; lia) Rhold Hby).
        exists R1. split; [by_run Hms|].
        symex_reg HR1 (26%bv : reg) as G25'. symex_reg HR1 (25%bv : reg) as G22'. symex_reg HR1 (23%bv : reg) as G24'. symex_reg HR1 (19%bv : reg) as G18'.
        cbn [famA] in G22'. rewrite bmod_get in G22' by exact Hby.
        rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in G22';
          [| clear - Hby; lia | clear - Rbits Hb3; lia | clear - Hby Rbits Hb3; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby); assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia].
        split.
        { unfold JREG; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
          split; [lfix_close Hfr HR1|]. regs_via Hfr.
          - rewrite G24'. rewrite szwrap32_small by (clear - Hh32 CI0 Rnh Rnx0; lia). reflexivity.
          - rewrite G22'. f_equal. lia.
          - rewrite G18'. rewrite lor8_small by (clear - Rbits Hb3; lia). reflexivity.
          - rewrite G25'. f_equal. lia. }
        cbn [w_s w_c w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_in ir_ret].
        split; [clear - Rbits Hb3; lia|].
        split.
        { pose proof (pull_hold_lt _ _ _ Rhold ltac:(clear - Rbits; lia) Hby) as HH.
          unfold RINV; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
          clear - HH Hh32 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Hb3. repeat (split; [lia|]). exact (proj2 HH). }
        repeat (split; [reflexivity|]). reflexivity.
    - (* [comment removed for export] *)
      arm_symex ilT 8%nat [true; true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      split.
      { unfold JREG; cbn [w_r]. split; [lfix_close Hfr HR1|]. regs_via Hfr. }
      cbn [w_s w_c w_r]. split; [exact Hb3|]. split; [exact RI|]. repeat (split; [reflexivity|]). reflexivity.
  Qed.

  (* [comment removed for export] *)
  (** typedo_B_f6U: a part of typedo_B_t1U's proof below (its t = 1 branch, then the cv_flush v = Z_TREES branch;
      typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the part uses, in
      context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_f6U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t = 1)
      (CS8 : cv_S v mod 8 = 0)
      (HS7 : Z.land (cv_S v) 7 = 0)
      (F6 : cv_flush v = Z_TREES),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ALeave {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1 CS8 HS7 F6.
        arm_symexS ilS 60%nat [false; true; false; false; false] [RVal (ELit 16209); RVal (EVar 35%nat); RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r1 [ir_ret r1 mod 2 ^ 64] NoVals (famA c s)
          (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
        55: (symex_auto; try arm_side).
        54: (symex_auto; try arm_side).
        53: (symex_auto; try arm_side).
        52: (symex_auto; try arm_side).
        51: (symex_auto; try arm_side).
        50: (symex_auto; try arm_side).
        49: (symex_auto; try arm_side).
        48: (symex_auto; try arm_side).
        47: (symex_auto; try arm_side).
        46: (symex_auto; try arm_side).
        45: (symex_auto; try arm_side).
        44: (symex_auto; try arm_side).
        43: (symex_auto; try arm_side).
        42: (symex_auto; try arm_side).
        41: (symex_auto; try arm_side).
        40: (symex_auto; try arm_side).
        39: (symex_auto; try arm_side).
        38: (symex_auto; try arm_side).
        37: (symex_auto; try arm_side).
        36: (symex_auto; try arm_side).
        35: (symex_auto; try arm_side).
        34: (symex_auto; try arm_side).
        33: (symex_auto; try arm_side).
        32: (symex_auto; try arm_side).
        31: (symex_auto; try arm_side).
        30: (symex_auto; try arm_side).
        29: (symex_auto; try arm_side).
        28: (symex_auto; try arm_side).
        27: (symex_auto; try arm_side).
        26: (symex_auto; try arm_side).
        25: (symex_auto; try arm_side).
        24: (symex_auto; try arm_side).
        23: (symex_auto; try arm_side).
        22: (symex_auto; try arm_side).
        21: (symex_auto; try arm_side).
        20: (symex_auto; try arm_side).
        19: (symex_auto; try arm_side).
        18: (symex_auto; try arm_side).
        17: (symex_auto; try arm_side).
        16: (symex_auto; try arm_side).
        15: (symex_auto; try arm_side).
        14: (symex_auto; try arm_side).
        13: (symex_auto; try arm_side).
        12: (symex_auto; try arm_side).
        11: (symex_auto; try arm_side).
        10: (symex_auto; try arm_side).
        9: (symex_auto; try arm_side).
        8: (symex_auto; try arm_side).
        7: (symex_auto; try arm_side).
        6: (symex_auto; try arm_side).
        5: (symex_auto; try arm_side).
        4: (symex_auto; try arm_side).
        3: (symex_auto; try arm_side).
        2: (symex_auto; try arm_side).
        1: (symex_auto; try arm_side).
        all: try (rewrite HS7; reflexivity).
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "FIXED TREES LEFT" G end.
        set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__lenfix)).
        set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__distfix)).
        set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
        set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
        assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
        { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
        { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
        { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
          replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
          apply (is6_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
          rewrite (le4_eqm 21474836489 9) by reflexivity.
          apply (is6_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
        rewrite Efx in HM4.
        assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
        { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
          apply (is6_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        exists R', M5, pc6_leave. split; [subst M5 M4 M3 M2 M1; rewrite El in Hms; by_run Hms|].
        cbn [arm_post]. split; [reflexivity|]. split.
        2:{ subst M5 M4 M3 M2 M1.
            do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
            apply MFRAME_refl. }
        split; [exact HM5|]. split.
        { apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | (* B6 (C): bk_ok at the literal mode LEN_ closed from the mode alone (one local one-step equation and a
               rewrite), in place of bk_side, whose cbn left the kernel a conversion between two projections of the
               six-setter state (a proof-only change) *)
            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia]. }
        split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity|].
        symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'. symex_reg HR' (27%bv : reg) as G26'.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_bits irset_hold].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
                | exact G22'
                | rewrite G18'; first [reflexivity | rewrite szwrap32_small by (clear - Hb3 Rbits; lia); reflexivity | f_equal; lia]
                | rewrite G26'; apply zw_neg_mod
                | match goal with |- ?G => idtac "FIXED TREES REG LEFT" G end ].
  Qed.

  (** typedo_B_nf6U: a part of typedo_B_t1U's proof below (its t = 1 branch, then the cv_flush v <> Z_TREES branch;
      typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the part uses,
      in context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_nf6U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t = 1)
      (CS8 : cv_S v mod 8 = 0)
      (HS7 : Z.land (cv_S v) 7 = 0)
      (F6 : cv_flush v <> Z_TREES),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ARun () {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1 CS8 HS7 F6.
      arm_symexS ilS 40%nat [false; true; false; false; true] [RVal (ELit 16209); RVal (EVar 35%nat)] (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      52: (symex_auto; try arm_side).
      51: (symex_auto; try arm_side).
      50: (symex_auto; try arm_side).
      49: (symex_auto; try arm_side).
      48: (symex_auto; try arm_side).
      47: (symex_auto; try arm_side).
      46: (symex_auto; try arm_side).
      45: (symex_auto; try arm_side).
      44: (symex_auto; try arm_side).
      43: (symex_auto; try arm_side).
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      all: try (rewrite HS7; reflexivity).
      all: lazymatch goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "LEFTT2" G end.
      set (M2 := wbytes M1 (zw (cv_S v + 120)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__lenfix)).
      set (M3 := wbytes M2 (zw (cv_S v + 128)) (Z_to_le_bytes 8 AddrU.d_inflate__fixedtables__distfix)).
      set (M4 := wbytes M3 (zw (cv_S v + 136)) (Z_to_le_bytes 8 21474836489)).
      set (M5 := wbytes M4 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16199)).
      assert (HM2 : LMEM v (mkW (iset_lencode s1 CLenfix) c r') M2).
      { apply (LMEM_store_scalar v C _ c r' _ M1 120 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_lencode_h M1 (cv_S v) _ _ CLenfix (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM3 : LMEM v (mkW (iset_distcode (iset_lencode s1 CLenfix) CDistfix) c r') M3).
      { apply (LMEM_store_scalar v C _ c r' _ M2 128 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_distcode_h M2 (cv_S v) _ _ CDistfix (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM4 : LMEM v (mkW (iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5) c r') M4).
      { apply (LMEM_store_scalar v C _ c r' _ M3 136 _ HM3); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        subst M4. rewrite (wbytes_sd_split M3 (cv_S v + 136) 21474836489).
        replace (cv_S v + 136 + 4) with (cv_S v + 140) by lia. change (Z.shiftr 21474836489 32) with 5.
        apply (is6_upd_distbits_h _ (cv_S v) _ _ 5); [| clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
        rewrite (le4_eqm 21474836489 9) by reflexivity.
        apply (is6_upd_lenbits_h M3 (cv_S v) _ _ 9 (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (Efx : iset_distbits (iset_lenbits (iset_distcode (iset_lencode s1 CLenfix) CDistfix) 9) 5 = fixedtables s1) by (clear; unfold fixedtables; destruct s1; reflexivity).
      rewrite Efx in HM4.
      assert (HM5 : LMEM v (mkW (iset_mode (fixedtables s1) LEN_) c r') M5).
      { apply (LMEM_store_scalar v C _ c r' _ M4 8 _ HM4); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M4 (cv_S v) _ _ LEN_ (lm_sc _ _ _ HM4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM5 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M5, (arm6_pc (is_mode (iset_mode (fixedtables s1) LEN_))). split; [eapply msteps_trans; [| exact Hms2]; subst M5 M4 M3 M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; clear; split; [| split]; unfold fixedtables; destruct s; reflexivity |]].
      - split; [exact HM5|]. split; [subst M5 M4 M3 M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; try (clear; unfold fixedtables; destruct s; reflexivity);
          [live_mode_tac | exact Xret | exact Xmsg
          | (* B6 (C): bk_ok at the literal mode LEN_ closed from the mode alone (one local one-step equation and a
               rewrite), in place of bk_side, whose cbn left the kernel a conversion between two projections of the
               six-setter state (a proof-only change) *)
            assert (Mm : forall x m, is_mode (iset_mode x m) = m) by reflexivity;
            unfold bk_ok; rewrite Mm; split; intros E; exfalso; clear - E; cbv [LEN_ LENEXT DIST] in E; lia].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M5 M4 M3 M2 M1.
        do 5 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
        apply MFRAME_refl.
  Qed.

  (** typedo_B_t3U: a tail of typedo_B_t1U's proof below (its t <> 1 branch; typedo_B_t1U calls it there) as a named Section lemma (      Qed in the gate): the hypotheses the tail uses, in
      context order, with their context names, let-bound names as let binders.
      Generated by                                       (            's                  , lets kept) from a Show dump. *)
  Lemma typedo_B_t3U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0)
      (T1 : t <> 1),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (ARun () {| w_s := iset_mode s1 BAD; w_c := icset_msg c MSG_invalid_block_type; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0 T1.
    (* [comment removed for export] *)
    assert (T3 : t = 3) by lia.
    arm_symexS ilS 40%nat [true; true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
      (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
    44: (symex_auto; try arm_side).
    43: (symex_auto; try arm_side).
    42: (symex_auto; try arm_side).
    41: (symex_auto; try arm_side).
    40: (symex_auto; try arm_side).
    39: (symex_auto; try arm_side).
    38: (symex_auto; try arm_side).
    37: (symex_auto; try arm_side).
    36: (symex_auto; try arm_side).
    35: (symex_auto; try arm_side).
    34: (symex_auto; try arm_side).
    33: (symex_auto; try arm_side).
    32: (symex_auto; try arm_side).
    31: (symex_auto; try arm_side).
    30: (symex_auto; try arm_side).
    29: (symex_auto; try arm_side).
    28: (symex_auto; try arm_side).
    27: (symex_auto; try arm_side).
    26: (symex_auto; try arm_side).
    25: (symex_auto; try arm_side).
    24: (symex_auto; try arm_side).
    23: (symex_auto; try arm_side).
    22: (symex_auto; try arm_side).
    21: (symex_auto; try arm_side).
    20: (symex_auto; try arm_side).
    19: (symex_auto; try arm_side).
    18: (symex_auto; try arm_side).
    17: (symex_auto; try arm_side).
    16: (symex_auto; try arm_side).
    15: (symex_auto; try arm_side).
    14: (symex_auto; try arm_side).
    13: (symex_auto; try arm_side).
    12: (symex_auto; try arm_side).
    11: (symex_auto; try arm_side).
    10: (symex_auto; try arm_side).
    9: (symex_auto; try arm_side).
    8: (symex_auto; try arm_side).
    7: (symex_auto; try arm_side).
    6: (symex_auto; try arm_side).
    5: (symex_auto; try arm_side).
    4: (symex_auto; try arm_side).
    3: (symex_auto; try arm_side).
    2: (symex_auto; try arm_side).
    1: (symex_auto; try arm_side).
    set (M2 := wbytes M1 (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_8)).
    set (M3 := wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)).
    set (c' := icset_msg c MSG_invalid_block_type).
    assert (HM2 : LMEM v (mkW s1 c' r') M2) by (exact (LMEM_store_msg v C s1 c r' M1 MSG_invalid_block_type HM1 Hput)).
    assert (HM3 : LMEM v (mkW (iset_mode s1 BAD) c' r') M3).
    { apply (LMEM_store_scalar v C s1 c' r' _ M2 8 _ HM2); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
      apply (is6_upd_mode_h M2 (cv_S v) _ s1 BAD (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    pose proof (icset_msg_facts c MSG_invalid_block_type) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    arm_disp C HM3 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M3, (arm6_pc (is_mode (iset_mode s1 BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M3 M2 M1; rewrite El in Hms; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
    - split; [exact HM3|]. split; [subst M3 M2 M1; retc_tower C HRC|]. split.
      + apply (LX_step0 v s c r1 _ c' r' HX NH NB); subst s1 r' c'; try reflexivity; [live_mode_tac | exact Xret | rewrite F11; unfold MSG_invalid_block_type; lia | bk_side].
      + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
        unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
        split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
        regs_via2 Hfr2 Hfr.
        * exact G22'.
        * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
    - subst M3 M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (** typedo_B_t1U: a tail of typedo_B_sim's proof below (typedo_B_sim calls it at the cut) as a named Section lemma
      (      Qed in the gate): the hypotheses the tail uses, in context order, with their context names, let-bound names
      as let binders. Generated by                                       (            's                  , lets kept)
      from a Show dump. *)
  Lemma typedo_B_t1U :
    forall (v : icv)
      (s : inflate_state)
      (c : icall)
      (r1 : iregs)
      (R1 : bvmap 5 word)
      (M : word -> option byte)
      (C : ictx v)
      (HM : LMEM v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HRC : RETC v {| w_s := s; w_c := c; w_r := r1 |} M)
      (HX : LX v {| w_s := s; w_c := c; w_r := r1 |})
      (HF : LFIX v R1)
      (G24 : getr R1 23 = zw (ir_have (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G9 : getr R1 9 = zw (cv_P0 v + ir_put (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G22 : getr R1 25 = zw (ir_hold (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G18 : getr R1 19 = zw (ir_bits (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (G25 : getr R1 26 = zw (cv_I0 v + ir_next (w_r {| w_s := s; w_c := c; w_r := r1 |})))
      (RI : RINV (cv_NI v) (cv_NO v) r1)
      (CI : CINV (cv_NI v) (cv_NO v) c)
      (Hmode : is_mode s = TYPE \/ is_mode s = TYPEDO)
      (Hb3 : 3 <= ir_bits r1)
      (Cret : ret_ok (getr (cv_R0 v) 1))
      (Csp : 458752 + 256 + 208 <= cv_sp v /\ cv_sp v < 2 ^ 63 /\ cv_sp v mod 16 = 0)
      (CZP : 0 < cv_ZP v /\ cv_ZP v + 112 < 2 ^ 63 /\ cv_ZP v mod 8 = 0)
      (CS : 0 < cv_S v /\ cv_S v + 7176 < 2 ^ 63 /\ cv_S v mod 16 = 0)
      (CI0 : 0 < cv_I0 v /\ cv_I0 v + cv_NI v < 2 ^ 63 /\ 4 <= cv_NI v < 2 ^ 31)
      (CP0 : 0 < cv_P0 v /\ cv_P0 v + cv_NO v < 2 ^ 63 /\ 0 <= cv_NO v < 2 ^ 31)
      (CWB : 0 <= cv_WB v /\ cv_WB v + cv_WN v < 2 ^ 63 /\ (cv_WN v = 0 /\ cv_WB v = 0 \/ 0 < cv_WN v <= 2 ^ 23 /\ 0 < cv_WB v /\ cv_WB v mod 16 = 0))
      (Cflush : 0 <= cv_flush v <= 6)
      (CTOT0 : 0 <= cv_TOT0 v < 2 ^ 64)
      (Chooks : 0 <= cv_fa v < 2 ^ 64 /\ 0 <= cv_ff v < 2 ^ 64 /\ 0 <= cv_opq v < 2 ^ 64)
      (Cnofast : True)
      (CoZ : offimg (cv_ZP v) 112)
      (CoS : offimg (cv_S v) 7176)
      (CoI : 0 < cv_NI v -> offimg (cv_I0 v) (cv_NI v))
      (CoP : 0 < cv_NO v -> offimg (cv_P0 v) (cv_NO v))
      (CoW : offimg (cv_WB v) (cv_WN v))
      (CfZ : sep (cv_sp v - 256 - 208) (256 + 208) (cv_ZP v) 112)
      (CfS : sep (cv_sp v - 256 - 208) (256 + 208) (cv_S v) 7176)
      (CfI : 0 < cv_NI v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_I0 v) (cv_NI v))
      (CfP : 0 < cv_NO v -> sep (cv_sp v - 256 - 208) (256 + 208) (cv_P0 v) (cv_NO v))
      (CfW : sep (cv_sp v - 256 - 208) (256 + 208) (cv_WB v) (cv_WN v))
      (CZS : sep (cv_ZP v) 112 (cv_S v) 7176)
      (CZI : sep (cv_ZP v) 112 (cv_I0 v) (cv_NI v))
      (CZO : sep (cv_ZP v) 112 (cv_P0 v) (cv_NO v))
      (CZW : sep (cv_ZP v) 112 (cv_WB v) (cv_WN v))
      (CSI : 0 < cv_NI v -> sep (cv_S v) 7176 (cv_I0 v) (cv_NI v))
      (CSP : 0 < cv_NO v -> sep (cv_S v) 7176 (cv_P0 v) (cv_NO v))
      (CSW : sep (cv_S v) 7176 (cv_WB v) (cv_WN v))
      (CIP : sep (cv_I0 v) (cv_NI v) (cv_P0 v) (cv_NO v))
      (CIW : 0 < cv_NI v -> sep (cv_I0 v) (cv_NI v) (cv_WB v) (cv_WN v))
      (CPW : 0 < cv_NO v -> sep (cv_P0 v) (cv_NO v) (cv_WB v) (cv_WN v))
      (Csp47 : cv_sp v <= 2 ^ 47)
      (CSb : cv_S v + 7176 <= cv_sp v - 256 - 208)
      (Mrod : rod6_clear M)
      (Msc : is6_scalars M (cv_S v) {| q_strm := cv_ZP v; q_window := cv_WB v |} (iset_head s (cv_hd v)))
      (Mlens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s)))
      (Mwork : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s)))
      (Mcodes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s)))
      (Mwin : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s)))
      (Minp : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c)))
      (Mout : cells s6u_segs M (cv_P0 v) 1 1 (ir_put r1) (arr_get (ic_outbuf c)))
      (Mzs : izs6 v M c)
      (Mfr : iframe6 v M)
      (Moutc : cell s6u_segs M (cv_sp v - 256 + 88) 8 (ir_out r1))
      (Mleftc : cell s6u_segs M (cv_sp v - 256 + 112) 8 (ir_left r1))
      (Mmap_f : forall x : word, cv_sp v - 256 - 208 <= bv_unsigned x < cv_sp v - 256 - 208 + (256 + 208) -> M x <> None)
      (Mmap_Z : forall x : word, cv_ZP v <= bv_unsigned x < cv_ZP v + 112 -> M x <> None)
      (Mmap_S : forall x : word, cv_S v <= bv_unsigned x < cv_S v + 7176 -> M x <> None)
      (Mmap_P : forall x : word, cv_P0 v <= bv_unsigned x < cv_P0 v + cv_NO v -> M x <> None)
      (Mmap_W : cv_WN v <> 0 -> forall x : word, cv_WB v <= bv_unsigned x < cv_WB v + cv_WN v -> M x <> None)
      (Fsv : forall r o : Z, In (r, o) saved_slots -> cell s6u_segs M (cv_sp v - 256 + o) 8 (bv_unsigned (getr (cv_R0 v) (Z_to_bv 5 r))))
      (Fflush : cell s6u_segs M (cv_sp v - 256 + 136) 8 (cv_flush v))
      (Flens : cell s6u_segs M (cv_sp v - 256 + 128) 8 (cv_S v + 168))
      (Fnlens : cell s6u_segs M (cv_sp v - 256 + 120) 8 (- (cv_S v + 169)))
      (Fm16224 : cell s6u_segs M (cv_sp v - 256 + 104) 8 (-16180))
      (Fjtab : cell s6u_segs M (cv_sp v - 256 + 96) 8 AddrU.a_inflate_1)
      (Fbad : cell s6u_segs M (cv_sp v - 256 + 80) 8 16209)
      (Fin : cell s6u_segs M (cv_sp v - 256 + 72) 8 (cv_NI v - 4))
      (Fsane : cell s6u_segs M (cv_sp v - 256 + 56) 8 (cv_S v + 7160))
      (Ffl5 : cell s6u_segs M (cv_sp v - 256 + 48) 8 (cv_flush v - 5))
      (Fnext : cell s6u_segs M (cv_sp v - 256 + 40) 8 (cv_S v + 160))
      (Fwork : cell s6u_segs M (cv_sp v - 256 + 32) 8 (cv_S v + 808))
      (Fcodes : cell s6u_segs M (cv_sp v - 256 + 24) 8 (cv_S v + 1384))
      (Flenb : cell s6u_segs M (cv_sp v - 256 + 16) 8 (cv_S v + 136))
      (Fdistb : cell s6u_segs M (cv_sp v - 256 + 8) 8 (cv_S v + 140))
      (Mret : cell s6u_segs M (cv_sp v - 256 + 64) 8 (ir_ret r1))
      (Xwrap : id (((is_wrap s = 5 \/ is_wrap s = 1) \/ is_wrap s = 0 /\ 8 <= is_wbits s) \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwbits : id ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD) \/ 8 <= is_wbits s <= 23) /\ (cv_WN v = 0 \/ 1 <= is_wbits s /\ cv_WN v = 2 ^ is_wbits s)))
      (Xlive : live_mode (is_mode s))
      (Xflags : id (is_flags s = 0 \/ is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_out r1 = ir_left r1 \/ is_flags s = -1 /\ is_wrap s = 0 \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))
      (Xin : ir_in r1 = cv_NI v)
      (Xret : - 2 ^ 31 <= ir_ret r1 < 2 ^ 31)
      (Xmsg : -1 <= ic_msg c <= 27)
      (Xhd : is_havedict s = 0 \/ is_havedict s = 1)
      (Xbk : bk_ok (is_mode s) (is_back s))
      (Xfg : id (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))
      (Xwrap_rng : 0 <= is_wrap s <= 7)
      (Xwbits_rng : 0 <= is_wbits s <= 23)
      (G2 : getr R1 2 = zw (cv_sp v - 256))
      (G27 : getr R1 8 = zw (cv_S v))
      (G13 : getr R1 13 = zw (cv_ZP v))
      (G8 : getr R1 18 = zw (cv_ZP v))
      (G11 : getr R1 11 = zw (cv_flush v))
      (G1 : getr R1 1 = zw 16209)
      (G3 : getr R1 3 = getr (cv_R0 v) 3)
      (G4 : getr R1 4 = getr (cv_R0 v) 4)
      (Rnx0 : 0 <= ir_next r1)
      (Rhv0 : 0 <= ir_have r1)
      (Rnh : ir_next r1 + ir_have r1 = cv_NI v)
      (Rpt0 : 0 <= ir_put r1)
      (Rlf0 : 0 <= ir_left r1)
      (Rpl : ir_put r1 + ir_left r1 = cv_NO v)
      (Rin : ir_in r1 = cv_NI v)
      (Rout : ir_left r1 <= ir_out r1 <= cv_NO v)
      (Routp : ir_out r1 - ir_left r1 <= ir_put r1)
      (Rbits : 0 <= ir_bits r1 < 64)
      (Rhold : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (Rhold64 : 0 <= ir_hold r1 < 2 ^ 64)
      (Cil : arr_len (ic_input c) = cv_NI v)
      (Col : arr_len (ic_outbuf c) = cv_NO v)
      (Cni0 : 0 <= ic_next_in c)
      (Cai0 : 0 <= ic_avail_in c)
      (Cnai : ic_next_in c + ic_avail_in c = cv_NI v)
      (Cno0 : 0 <= ic_next_out c)
      (Cao0 : 0 <= ic_avail_out c)
      (Cnao : ic_next_out c + ic_avail_out c = cv_NO v)
      (Cinb : forall i : Z, 0 <= i < cv_NI v -> 0 <= arr_get (ic_input c) i < 256)
      (Coutb : forall i : Z, 0 <= i < cv_NO v -> 0 <= arr_get (ic_outbuf c) i < 256)
      (Cti : 0 <= ic_total_in c < 2 ^ 64)
      (Cto : 0 <= ic_total_out c < 2 ^ 64)
      (Cad : 0 <= ic_adler c < 2 ^ 64)
      (Cdt : - 2 ^ 31 <= ic_data_type c < 2 ^ 31)
      (Hh1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1)
      (NH : is_mode s <> HEAD)
      (NB : is_mode s <> BAD),
    let t : Z := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 in
    let lastv : Z := ir_hold r1 mod 2 ^ 1 in
    forall (Ht : 0 <= t < 4)
      (Hlastv : 0 <= lastv < 2)
      (Et : ir_hold r1 mod 2 ^ 3 / 2 ^ 1 = t)
      (El : ir_hold r1 mod 2 ^ 1 = lastv)
      (Hput : 0 <= ir_put r1 <= cv_NO v),
    let r' : iregs := r_drop3 r1 in
    forall (HM0 : LMEM v {| w_s := s; w_c := c; w_r := r' |} M),
    let s1 : inflate_state := iset_last s lastv in
    let M1 : word -> option byte := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv) in
    forall (HM1 : LMEM v {| w_s := s1; w_c := c; w_r := r' |} M1)
      (T2 : t <> 2)
      (T0 : t <> 0),
    exists (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z), msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom) /\ arm_post v {| w_s := s; w_c := c; w_r := r1 |} M (if t =? 1 then if cv_flush v =? Z_TREES then ALeave {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |} else ARun () {| w_s := iset_mode (fixedtables s1) LEN_; w_c := c; w_r := r' |} else ARun () {| w_s := iset_mode s1 BAD; w_c := icset_msg c MSG_invalid_block_type; w_r := r' |}) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB t lastv Ht Hlastv Et El Hput r' HM0 s1 M1 HM1 T2 T0.
    destruct (Z.eqb_spec t 1) as [T1|T1].
    { (* [comment removed for export] *)
      (* zlib 1.4 (                 , after flush's 1.4 text below): the fixed tables are set by a CALL to
         inflate_fixed(state), with UBSan's null and 8-alignment checks on state; both branches walk through it *)
      assert (CS8 : cv_S v mod 8 = 0).
      { clear - CS. destruct CS as (_ & _ & H16). apply Z.mod_divide in H16; [|lia]. destruct H16 as [k Hk]. rewrite Hk.
        replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia. }
      assert (HS7 : Z.land (cv_S v) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact CS8).
      destruct (Z.eqb_spec (cv_flush v) Z_TREES) as [F6|F6].
      { (* E8c (      ): fixed tables with Z_TREES: the 2 type bits dropped, then the leave (+ 0x2818 -> + 0x2564) *)
        exact (typedo_B_f6U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1 CS8 HS7 F6).
              }
        exact (typedo_B_nf6U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1 CS8 HS7 F6).
      }
        exact (typedo_B_t3U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0 T1).
  Qed.

  Lemma typedo_B_sim : forall v s c r1 R1 M,
    ictx v -> LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JREG v (mkW s c r1) R1 ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c ->
    (is_mode s = TYPE \/ is_mode s = TYPEDO) -> 3 <= ir_bits r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (typedo_B (cv_flush v) (mkW s c r1)) R' M' pc'.
  Proof.
    intros v s c r1 R1 M C HM HRC HX HJ RI CI Hmode Hb3.
    destruct HJ as (HF & G24 & G9 & G22 & G18 & G25).
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. open_fix HF. open_rinv RI. open_cinv CI.
    pose proof Rhold as Hh1.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (clear - Hmode; destruct Hmode as [E|E]; rewrite E; cbv; discriminate).
    unfold typedo_B. cbn [w_s w_c w_r].
    set (t := (ir_hold r1 / 2 ^ 1) mod 2 ^ 2). set (lastv := ir_hold r1 mod 2 ^ 1).
    assert (Ht : 0 <= t < 4) by (subst t; apply Z.mod_pos_bound; lia).
    assert (Hlastv : 0 <= lastv < 2) by (subst lastv; apply Z.mod_pos_bound; lia).
    (* [comment removed for export] *)
    assert (Et : (ir_hold r1 mod 2 ^ 3) / 2 ^ 1 = t).
    { subst t. clear - Hh1. rewrite <- (Z.mod_small ((ir_hold r1 mod 2 ^ 3) / 2 ^ 1) (2 ^ 2)).
      2:{ split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 1 * 2 ^ 2) with (2 ^ 3). apply Z.mod_pos_bound; lia. }
      rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
      apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.shiftr_spec, Z.land_spec by lia.
      destruct (Z_lt_le_dec n 2).
      - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
      - rewrite (Z.ones_spec_high 2 n) by lia. rewrite !andb_false_r. reflexivity. }
    assert (El : ir_hold r1 mod 2 ^ 1 = lastv) by reflexivity.
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    (* [comment removed for export] *)
    set (r' := r_drop3 r1).
    assert (HM0 : LMEM v (mkW s c r') M) by (apply (LMEM_regs v s c r1 c r' M HM); reflexivity).
    set (s1 := iset_last s lastv).
    set (M1 := wbytes M (zw (cv_S v + 12)) (Z_to_le_bytes 4 lastv)).
    assert (HM1 : LMEM v (mkW s1 c r') M1).
    { apply (LMEM_store_scalar v C s c r' s1 M 12 _ HM0); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
      apply (is6_upd_last_h M (cv_S v) _ s lastv Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    (* [comment removed for export] *)
    destruct (Z.eqb_spec t 2) as [T2|T2].
    { (* [comment removed for export] *)
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      arm_symexS ilS 30%nat [true; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16196)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 TABLE) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M1 (cv_S v) _ s1 TABLE (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s1 TABLE))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
    destruct (Z.eqb_spec t 0) as [T0|T0].
    { (* [comment removed for export] *)
      replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      arm_symexS ilS 30%nat [false; false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x64c))) M s6u_rom) R' HR' Hfr Hms.
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16193)).
      assert (HM2 : LMEM v (mkW (iset_mode s1 STORED) c r') M2).
      { apply (LMEM_store_scalar v C s1 c r' _ M1 8 _ HM1); [clear; lia | cbn; clear; lia | exact Hput | | st_eq | st_eq | st_eq | st_eq].
        apply (is6_upd_mode_h M1 (cv_S v) _ s1 STORED (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s1 STORED))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; rewrite El in Hms; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [subst s1; split; [reflexivity | split; reflexivity] |]].
      - split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        + apply (LX_step0 v s c r1 _ c r' HX NH NB); subst s1 r'; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        + symex_reg HR' (25%bv : reg) as G22'. symex_reg HR' (19%bv : reg) as G18'.
          unfold LREG_arm, LVARS; cbn [w_r]. subst r'. cbn [r_drop3 ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr.
          * exact G22'.
          * rewrite G18'. rewrite szwrap32_small by (clear - Hb3 Rbits; lia). reflexivity.
      - subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
        exact (typedo_B_t1U v s c r1 R1 M C HM HRC HX HF G24 G9 G22 G18 G25 RI CI Hmode Hb3 Cret Csp CZP CS CI0 CP0 CWB Cflush CTOT0 Chooks Cnofast CoZ CoS CoI CoP CoW CfZ CfS CfI CfP CfW CZS CZI CZO CZW CSI CSP CSW CIP CIW CPW Csp47 CSb Mrod Msc Mlens Mwork Mcodes Mwin Minp Mout Mzs Mfr Moutc Mleftc Mmap_f Mmap_Z Mmap_S Mmap_P Mmap_W Fsv Fflush Flens Fnlens Fm16224 Fjtab Fbad Fin Fsane Ffl5 Fnext Fwork Fcodes Flenb Fdistb Mret Xwrap Xwbits Xlive Xflags Xin Xret Xmsg Xhd Xbk Xfg Xwrap_rng Xwbits_rng G2 G27 G13 G8 G11 G1 G3 G4 Rnx0 Rhv0 Rnh Rpt0 Rlf0 Rpl Rin Rout Routp Rbits Rhold Rhold64 Cil Col Cni0 Cai0 Cnai Cno0 Cao0 Cnao Cinb Coutb Cti Cto Cad Cdt Hh1 NH NB Ht Hlastv Et El Hput HM0 HM1 T2 T0).
  Qed.
End ArmTYPE.
End FXG.
End InflA_Type.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6. Import InflA_Type.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(*           (    , ENGINE rows, text-local): E1/SymEx2Tac's symex with its side goals LEFT OPEN (the same normalisations,
   no symex_auto), so that the caller proves them one per sentence; the engine itself is unchanged. *)
Local Ltac symexS segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ unfold scs_denot;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        symex_cbn
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ cbn [pins_ok];
          repeat match goal with
                 | |- context [reg_of_nat (Z.to_nat ?z)] =>
                     let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                     change (reg_of_nat (Z.to_nat z)) with n
                 end;
          symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I
        | assert (Hvb : vb_goals EE vbx);
          [ cbn [vb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ cbn [fb_goals]; symex_cbn;
              repeat match goal with |- _ /\ _ => split end; try exact I;
              try (intros; symex_cbn; solve [auto | split; auto | lia])
            | assert (Hsok : rg_goals segs mem EE sok);
              [ cbn [rg_goals];
                repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
                unfold rg_goal; cbn [fst snd]; symex_cbn;
                repeat match goal with
                       | |- context [Z.to_nat ?e] =>
                           let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
                       end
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
Local Ltac arm_symexPS P C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  let pins := eval vm_compute in (P ++ xpins) in
  let vb := eval vm_compute in (arm_vb ++ xvb) in
  let pv := eval cbn [arm_pvals app] in (arm_pvals v r ++ xvals) in
  symexS s6u_segs C fuel dirs rds pins vb NoRegions pv rvals Fam F0' ms R HR Hfr Hms.
Local Ltac arm_symexS C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms :=
  arm_symexPS arm_pins C fuel dirs rds xpins xvb v r xvals rvals Fam ms R HR Hfr Hms.
Local Ltac st_eq :=
  first [ lazymatch goal with |- ?f ?l = ?f ?r => generalize r; clear; intros X; destruct X; reflexivity end
        | reflexivity ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ArmTYPE2.

  (* [comment removed for export] *)
  Lemma typedo_core : forall v s c r R M,
    ictx v -> (is_mode s = TYPE \/ is_mode s = TYPEDO) ->
    ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_TYPEDO ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Type2 ()) [] "#>sAp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5p'6g0000g001;S10g002[S11g0043S12g005Kg0067S13g006US14g007:S15g007_S16O1O1S17O1S18g008DS19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g008gS1BQ!sv&;!sd%CO1pB1000S1Dg009If5O1g00:US1Eg00:oS1Fg00;IS1Gg00;gS1H!sJ&=?S1IO3Q1FQ1GQ!s=+>TS1JO3O2g00?kS1Kf7g00A6S1Lf6f5f4O3f3f2O4g00BKS1Mg00C`S1Nf8!sf$DkS1O!s2&F6S1P!s2&GAS1Qf8O1Q1Lf7f6f5O3S1RO5f1Q1Kf9Q1Lf8f7f6O3S1S!t7$4g00HNS1Tg00HiS1Uf:Q1Lf9f8f7O3S1Vf5O3Q!sE$J5S1Wf:Q!s:/K?S1X!s:$!uC$LGS1Y!sI%6O3O2!s;$MUS1ZQ1A!s%$ZQ1D!s%$Z!v0$G!sm%MoS1[g00O2S1\g00P>S1]p,2fxf:g00Q?S1^Q1?g00QeS1_!xZ74!s214!s/'!xf$`O1S1aO1!s$%S1b!s1'!s$,S1cO2S1df9g00RCS1eO5Q!tS'2Q!tN$f!to$ff1Q1eO5S1gO3g00SNS1hf>Q1Lf=f<f;O3S1i!sm$T\S1jg00V6S1kg00WNS1lf>O1Q1iO3f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f2Q1Uf<Q1Lf;f:f9O3S1mf7!wV$Q1Wf=Q1Lf<f;f:O3S1nf8!s@&Xf=Q1nO2Q1Y!s0$f9!wf%!s]&>Q1if9!sR+>Q1i!sR%!s?$:O3O2Q!x3@Q1[Q1\!vO+>Q1df=!vE$Q1gO3Q1hfBQ1LfAf@f?O3S1of=Q1jQ1kQ1lfBO1Q1o!v1/!v&'!u|'!uv+0Q1Wf@Q1Lf?f>f=O3S1pf;!u0+AQ1Lf@f?f>O3S1q!u;%AQ1qf=!u;%!sL$BQ1o!sA%BQ1of>O3!uTPBQ1dfA!uT1FQ1LfEfDfCO3S1rfA!uT,FO1Q1r!uTKXfDQ1LfCfBfAO3S1s!tw%EQ1LfDfCfBO3S1tfA!}9'X\S1ufFfB!uT$g00YfS1vfFQ1rfB!#4&,g00[1S1wQ1rO1O1g00\ES1x!sH&@g00]YS1yfCg00^ZS1zQ18Q1_!|\1!#6P%{O1S1|O1S1}O1S1~g00_=S20O3S21!~S$_YS22g00`]S23!sa,O1S24O3!#6O$!yjRFQ1dfE!w<1JQ1LfIfHfGO3S25fE!w<,JO1Q25!w<KufHfD!y6&vfIQ1LfHfGfFO3S26fE!vf-Q1wQ2!uC$Q!v\,Q1yfFQ21O2Q!uV1!su$JQ25fF!sj35!sj6G!sj3!v@PJQ1dfI!v@1NQ1LfMfLfKO3S27fI!v@,NO1Q27!v@KvfLQ1LfKfJfIO3S28fH!uH21Lf!sF$O3S29!uS6J!uS3g00a;fNfH!yI$bGQ1yg00cGS2:!tk$!zB,6O1Q20g00dRS2;!s<-O2dO3S2<O2!{9$e5fOfI!{p'f@S2=g00f\S2>Q2>g00g9g00hGS2?!tB$iVS2@!s0$jgS2AfOO1!sc'l2S2BQ!s:%g00lNS2CQ!#9r%!{m%2D!|--!s%+!sB&EO1S2FO1S2GO1S2HO1S2IO2S2JO2!vT%g00lkS2K!t2&!sr$<O1S2L!t_$mKS2M!#<3'mifPf!sa$TQ2BQ2Mg00o4S2NfP!u%&!s=$>Q!s8%Q!#;k1!t]%O!ti%PO1S2QO1S2RO2Q!t_,Q2K!se/;O1S2SO2Q!tU,10?fQfK!tU011IS2TfQ!tU2!s8$!tU1!#=9&2Q!tV%U!#<l,2V!tY5!si%2L!tQ12SfRfL!tQ13^S2WfR!tQ2!s8$Q1N!s?&2!v]'=!te$:O1S2X!sE-B!s2&Q2CQ!xI%!x%%YO2S2ZO2!s$%g014ifSfM!tP164S2[fS!tP2!s8$Q1O!s?&!tP-2M!s=-B!s2&Q!t507?fTfN!sX-g018JS2\fT!t52!s8$Q1P!s?&!t5%E!~~$!}U%!s@$!vc$!v}'\!s8+!sp%!uA'!sl-=!s^+!v-'!{H&7O1S2]O1S2^O1S2_O2S2`!#?3&!sl%!ts,!x<+!t@&!x</!ua+9UfUfO!v;0lfU!tU+!s2$!tO${O1S2a!s\&:cfVfP!s\0QfV!vq+!s2$!u3->O1S2bO2S2c!sg&<0fWfQ!uw,!w'&=>S2dfW!so'!s2%Q!s\%!sQ2>IS2e!sQ-e!sQ2!sN'?TS2f!sN-f!sN-!t[&@`fXfR!s1$AoS2gg01BKfYfS!s9$CWS2hQ2NfYO1Q2!sM%DcfZfTO2Q2hQ2TfZO1Q2V!s@$Eof[fU!t:&MQ1Nf[!tI%hQ2Wf\!{|%\O1O2!#7/&1G;f\fV!sY,O!sF%!sY$[f]!{,%]!sY0HGf]fW!sJ&\!sJ%P!sJ%g01ISf^fX!s1$J`S2ig01KaS2jQ2jQ2Af^O1Q2?O2Q2@O2!{+$?!s1$S2kQ2N!sE%RO4g01L>f_fYO2Q2iQ!se+_!se1kQ2T!s:%V!sZ$MKf`fZ!uw/`!uD%!si-a!si4W!s:$1NfaO1O4!u^+NXfaf[!v9/a!ss4b!ss/S2l!sv$[!s=$1Ofb!sv0Oefbf\!sg&!sP%\!sP%P!sP%g01Q2fcf]!sJ&Nfc!v,$Q2T!s0%!u[%R?fdf^!sJ+d!sJ&W!s0$1!s7$!sN$SLfef_!sN+e!sN&[!s0$1Ofe!sN&TYfff`!sN+f!sN&\!s0$1Pff!sN&Uffgfa!v{/g!v-+Tfh!to$Q2W!s0$1Nfh!us0W3fhfb!vk/h!sc-i!sc&[!s0$1Ofi!sc0X@fifc!sT4\!sT%P!sT%g01YMfjfd!sN&Wfj!tW%jO1Q2[!s4%Ofj!sR&ZZfkfe!uD/k!t_+Wfl!sa%lO1Q2\!s4%Pfl!tc0[gflff!uH/l!sg+[fm!t<%m!sg%!s4$Pfm!sg0]4fmfgO2Q2=Q2A!sQ%!#6q,2^!#;h$mO2S2n!|_$^Afnfh!sX&>Q2Tfn!y,%2!zP,n!zP/!s\$_PfoQ1LfnfmflO3fjfb!ux$`\fjO1g01alfpQ1LfofnfmO3S2ofkfc!sJ$c7f!|r$p!sO$dCS2pQ2Nfp!uM%p!~R&eMQ1wQ2o!sK$fgS2q!sA%!si$h2fqQ1LfpfofnO3S2rflfd!sA$i?S2sQ1\fl!uE&qO!#>z77O1S2tO1S2u!v2%v!s,%wO2Q2Dg01jBS2xQ2xg01jaS2y!sE%zQ!#V242t!sB%{O1S2|O1S2}O1!u-$k@S2~Q1Gg01lRS30!uI$rO1!u?$7g01mjfrQ1LfqfpfoO3S31fmfeO4Q!u:%m!u:&r!u:9!s+%{O1S32O1S33O1S34!#AA,35!uD$Q!u,814!#@H$36O1S37O1S38O1S39!sc%Q!u0'o7S3:Q1wQ31!u0,20OfsQ1LfrfqfpO3S3;fnff!u0+n!u0&s!u0;!w=%!tz/<O2Q2XQ!w;$Q2zO1S3=O1S3>!sg-4!s/02]O1S3?!so3@!u1'21]S3A!u1$;!u1-36ftQ1LfsfrfqO3fofgO4g024BS3B!#@v+tO!#@d%1!uJ&pQ2\fu!uG&6O1!tv$y!}=%u!vO,24[S3C!#L4%tfsfrO3S3D!tO'!}b'265fuQ3Dfpfh!vU+pQ2W!t19N!t107@S3Eg028YS3FQ!t',g029mfvQ1LfuftfsO3S3Gfqfi!t0+qQ2[fv!t05g02;9S3Hg02<PS3IQ3GO!xt-2=dS3JQ3F!s>&!t;&?>f!u]$vfuftO3S3Kfrfj!vl$@Ifwfr!sX$KO1O3g02ASfxQ1LfwfvfuO3fsfk!sQ$B^S3LfxfsO2g02CkfyQ1LfxfwfvO3S3Mftfl!sO$E8S3NQ1\ft!yu$jQ2Afy!#4K&!y<+!y$+2!yc'!s%$3>O1S3OO1S3PO1S3QO1S3Rg02F:S3SQ3IQ3M!s]$5g02GQfzQ1LfyfxfwO3S3TfufmO4Q!tN%u!tN,z!#5s'RO2Q!sw$H_S3U!sw$T!sw+J7f{Q1LfzfyfxO3fvfn!uI$KES3Vfv!#6k+{O!#?20!vX$LIf|Q1Lf{fzfyO3fwfoO4Q3VfwQ2Nf|O1Q2R!sO$MWf}Q1Lf|f{fzO3fxfp!sO%xQ2Tf}!#8%$3g02Nef~Q1Lf}f|f{O3fyfq!sO%yQ2[f~!#9a$~!x#&P3p+01@Q1Lf~f}f|O3fzfrO4Q!|>-!sH$!|A,3Vf{Q2\p+01A!|1$!s0&!#T_&foQ1W!s:$Q1L!sb$f~f}O3!t[$lQ1Xp+01B!sB&A!sG&!#K%'E!s%'!#R\$2QAS3!st$B!{@&7O1S3X!#Kk'!sC16O1!sp+!sE22MO3S3YQ2=Q2Sg02RYS3Z!sC&O2S3[!#H]$E!s_5DO3!s>7!#LZ%!#Ty$3\!sK92a!tx92EO1S3]!#LQ&S3^!#JU'!#NS-!tp+!#NV%!t/'1H!s>&g02T2S3_!#Y\,!t4+xO3O2S3`!t$%3[Q2=!sw/_!tI%!s{-!x8$C!t;+!#Rd'6O1!s_,!#Nn'!sU-CQ2D!sH/!uM'Q1Tg02UGS3a!tg,O1!u\'!xQ&VVS3b!u^4!uy+!sA,3!xO&S3c!uH$`!sI'Sp!za&3U!s0&!#i/&!so$3cQ3Y!u|&^!uN%g02WoS3dQ2ZO1S3e!t5,!#C&$!tD-!#Su'!uH&!u-+XLS3f!tH'1N!v+&!vX%!v[%3eg02YbS3g!te'!t'%!s5'!t'&!sW,!uY&g02[9S3hp!|h&2!ss$!s5'Q1~!s\+!vd,\PS3i!vd1!v;%!s;+!|/1g02]lS3j!yb0_7S3kp!xW3!sG-`OS3l!{Q5C!|6:CO1Q!|%7C!|%7!sS$!{y+!#dM&!s$1!#cqN!sz$Q1d!u4$!#cw/p+01G!#40%Fp+01Ep+01DO3S3m!sT&!#d-%!sP$O1Q3m!#d1J!#4o/!uP&DO1Q!#4b3D!#4b@D!x5'2=Q2S!|l&D!|l$!#4W5D!wG:D!wG:D!wG7D!wG0!#4?=E!#4?9EO1Q!#4:3E!#4:,nO!#X@'S!sr,!{F&!t%,!#4I9F!#4I>E!#4I3F!#4I1E!#4I1Q!#4D'E!#4D2!~^&E!#4?<E!#4?0o!sv$n!sI'Sp!{6'U!s0&!#4?0o!w>0!t5'!~21!sC/!xH6E!xH:E!xH7E!xH0!v^&!#5L'E!#5L0EO!#5L;Q!#5G$C!#5G'F!#5G2!#53%C!#5B0CO!#5B;!#5-%D!#5=0D!#5=7!#4{%!w],!s;2!|]2!#53'!uu$kp!y<3!sB,!#5%5F!w>:F!w>:F!w>7F!w>0S3p!#5+:!|w:F!|w:F!|w7F!|w-q!|w5F!|w1F!|w>G!|w?F!|w4G!|w2F!|w<F!|w:F!|w=F!|w1r!sv$q!sI'!|w$D!|w+D!|w3r!wj5!|w+3pQ!{o2F!{o1F!{oDD!{o+G!{o:D!{o1D!{oDE!{o1E!{o?F!{o7F!{o>F!{o+F!{o4F!{o:G!{o:G!{o:G!{o7GO!#=rB!#=pRG!#=p%F!#=p3K!#=p%Jp+01Ip+01HO3S3s!sT&!#=p,KO1Q3s!#=pJ!}W7H!}W:H!}W7H!}W+!}T5H!}T1H!}T>I!}T?H!}T4I!}T2H!}T<I!}T:I!}T=I!}T1t!sd0!s|+!v%5I!v%+!su'!~$$G!~$+G!~$3t!yf0IO!#;y=I!zp:I!zp:I!zp7IO!#;y>I!#300I!#30CG!#30'J!#309G!#300G!#30CH!#300H!#30>I!#306I!#30=I!#30'I!#303I!#309J!w>:J!w>:J!w>7J!w>0S3u!#338!zu-J!zu:J!zu=J!zu1v!zu6J!zu7J!zu9H!zu+H!zu3v!uh5!#9w+u!ym3J!ym1J!ymDH!ym+K!ym:H!ym1H!ymDI!ym1I!ym?J!ym7J!ym>J!ym+J!ym4J!ym:K!ym:K!ym:K!ym7KO!#9w@!#9uRK!#9u%J!#9u3O!#9u%!w\$Mp+01LO3S3w!sT&!#9u,OO1Q3w!#9uI!{U+L!{U:M!{U=M!{U1x!{U6M!{U7M!{U9K!{U+K!{U3x!w;0MO!#7L=M!xE:M!xE:M!xE7MO!#7L>M!|]1M!|]DK!|]+N!|]:K!|]1K!|]DL!|]1L!|]?M!|]7M!|]>M!|]+M!|]4M!|]:N!w>:N!w>:N!w>7N!w>0S3y!|`7!za4N!za=N!za1z!za6N!za7N!za9L!za+L!za3z!uT5!#78+y!yY3N!yY1N!yYDL!yY+O!yY:L!yY1L!yYDM!yY1M!yY?N!yY7N!yY>N!yY+N!yY4N!yY:O!yY:O!yY:O!yY7OO!#78>!#76RO!#76%N!#763S!#76%Rp+01Qp+01PO3S3{!sT&!#76,SO1Q3{!#`wM!z~-P!{A=P!{A1|!{A6P!{A7P!{A9N!{A+N!{A3|!w#0PO!#6|=P!x1:P!x1:P!x17PO!#6|>P!|I1P!|IDO!|I+R!|I:O!|I1O!|IDP!|I1P!|I?Q!|I7Q!|I>Q!|I+Q!|I4Q!|I:R!w>:R!w>:R!w>7R!|IB!vu1P!vu+S!vu:P!vu1P!vuDQ!vu1Q!vu?R!vu7R!vu>R!vu+R!vu4R!vu:S!vu:S!vu:S!vu7S!vu>!#4>RS!#4>%R!#4>3W!#4>%Vp+01!}~$TO3S3}!sT&!#4>,WO1Q3}!#4>J!x`-R!x`+U!x`:S!x`1S!x`DT!x`1T!x`?U!x`7U!x`>U!x`+U!x`4U!x`:V!x`:V!x`:V!x`7V!x`@!vT4T!vT1T!vTDU!vT1U!vT?V!vT7V!vT>V!vT+V!vT4V!vT:W!vT:W!vT:W!vT7W!vT<!|4SW!|4&V!|44[!|4&Zp+01Yp+01XO3S3~!sT&!|4-[O1Q3~!#`SL!x?/V!x?1V!x?DX!x?1X!x??Y!x?7Y!x?>Y!x?+Y!x?4Y!x?:Z!x?:Z!x?:Z!x?7Z!x?>!u~9Y!u~1Y!u~?Z!u~7Z!u~>Z!u~+Z!u~4Z!u~:[!u~:[!u~:[!u~7[!u~:!{=S[!{=&Z!{=4_!{=&^p+01]p+01\O3S40!sT&!{=-_O1Q40!{=P!wi1[!wi1[!wi?]!wi7]!wi>]!wi+]!wi4]!wi:^!wi:^!wi:^!wi7^!wi<!uK4^!uK7^!uK>^!uK+^!uK4^!uK:_!uK:_!uK:_!uK7_!uK8!z4S_!z4&^!z44c!z4&bp+01ap+01`O3S41!sT&!z4-cO1Q41!#LqS!vy$`!w67`!w6>a!w6+a!w64a!w6:b!w6:b!w6:b!w67b!w6:!tj-b!tj+b!tj4b!tj:c!tj:c!tj:c!tj7c!tj6!xxSc!xx&b!xx4g!xx&fp+01ep+01dO3S42!sT&!xx-gO1Q42!#b{J!vU'd!vU+d!vU4e!vU:f!vU:f!vU:f!vU7f!vU0S4!$u1'!$6N6!sS$X!sh6!zh2!tD4M!$6N1fO!$6N&4!#w5&2M!sW&g!#6~'!s5'Q3]O2O2fQ!ta6g!ta7g!taAg!ta7!tE$S44!#5k$!t64h!t67h!t6Ah!t67h!uq%!ul3i!ul1i!ul+S45!#39/!sE,!t\3i!t\3!sZ1j!sZ7j!sZ/!tb3k!tb1k!tb-6!#MP+!sB,XO3g02aeS47!s@$XQ!|v%!sz$f0O2S48Q2=f0!sm&i231z!{t$3S49g02bCS4:g02bcS4;O1g02cOS4<Q!s3'oS4=Q1G!s3$dMS4>!s3+kS4?g02eOS4@!s;'f:S4Ag02fYS4BQ4Bg02g9S4Cg02gYS4DQ!sQ&Q4AQ!sG$Q!sB$h=S4E!$Cb$hhS4!u[$2MO2S4Gg02iKS4HQ!s<%3XO2S4IO4g02j2S4JO7Q!s}9Q!sx$Q4IQ!sc,]O2S4KO4Q4JO7O7g02jR!sb,CO2S4Lg02k4S4Mf0f2g02kfS4Ng02l@S4Og02l`S4PO2S4QQ1FQ!s9$m@f0f!|g$PO3dg02ml!u7%f1O3S4RO4S4Si244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y--X!y#&X!}J'0i277__arith!sT$7!y$&lO1f0O6i283Xw1!xT$8f0O1!yM4!z=,!yM%!s6&Q49Q4:!xi$Q!xq&Q!xl&Q!xg&Q4?!w39!wJ@G!wJ,!tI'2S4T!wO&!scBT!sc$!w|,Q4LQ4S!vf%!vZ%!vQ3!t2+Q!$,J-!v[&!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%T!~d4!#3{3i!u[%U!#4R4j!sU7j!sU%VQ!~F4l!sU7m!uU$!x+%2M!x#~4HQ4G!woIG!wo0S4W!wrG2M!wm%2M!}U&X!wk4nO1f1O6i2:2_!wL%:!ww&1f0O2!wy-12!s/&!wr,!x?9!x:/!#:{4!#=x6g!#=x9g!#=x6g!#=x/!#:v6!t17h!t1:h!t17h!t1-Q!#:N$!zP3D!~>+2D!~9~!~9+2DO2S4Y!yCIY!~4T!t,%Z!s4$D!~,9j!~,3!#=[7!w%6i!w%7i!w%/!#=p6!so6j!so7j!so+Q!#=\8\!wp+3\!wp~!wp+3\O2S4[!wpI[!wpT3\!#:Q%\!#6tI!vd3k!vd7k!vd,!sU2l!sU7l!sU&!#B@2m!#B@0m!#8i,!sf0m!s{'!|Q&a!|Q~!|Q,aO2S4\!w_I\!|QUa!#6k%a!w_9n!w_5!v02!vp$!zi&]!v0_W!uSBK!uSN4X!x>$]!uKJ!#8aB!sFy!zF3f!zF1f!zF+Q!#[e%!#>s'!#MB&!#WX%!{b'!#Q`$gO!#|}5gO!$HL044!t7$!so,_O2S4]!#5/0!$Gi$!#MW'!t}%!#At'!#No+!sU5!$H@,!sH$!tG,!ug&!#ND+!tV,h!tV&O2fN!uf6i!uf:i!uf7i!uf3U!t6,iO!$J}1!t61j!t6:j!t67j!t63V!t6,j!t6+!vq3l!vq?k!vq4l!vq2k!vq=l!vq1l!tQ+!#VP$!$O0%!ud-k!ud:k!ud7k!ud2!so/l!so:l!so7l!so+!v93n!v9?m!v94n!v92m!v9=n!v91n!v96!uE-n!uE:o!uE7o!uE;21!uE>20!uE3!sU%!uE,!sH%!uE'Gg02nKS4^Q4;g02nkS4_g02oWS4`!sD$30@!s-&iQ1G!$1,'2g031JS4a!s;$!%%N$O2S4bO3Q!s;&yO2S4cO3S4dg0323S4eO2!#7p&O3!#7r&g032_S4fQ1Gf!si$g!#7|&g033=S4h!#;3Sg033aS4!u#$16O2S4jg034DS4k!#K,+g034kS4lQ4B!#<A`j!#KQ'm!sVBj!#<q,_O2!s^+nO7S4oO8!#9t:i2;4__x!#Sr$;!uL$FQ1Gf0!xu/2M!v]%pQ2=f!zE'S4q!zH%pB112;f0!xr&2O1f3O2!#:`$i2<3_H!#9Q$<!#Lh$i2=1E!s1$=!#LmF!tQ'S!#3u/!{}+k!#4c;m!}P?l!}P4m!}P2l!{10!#>d4!ya+Q!y\;!xeW!x/%SO2S4r!xp0Q4nO7Q!yi+!x@>!x8-!vX&f0!vP$f0!vH'!x$91nO1f2!x$'!ws%!wn&!#>rB!x6<!#5'2!#<n$4]O2p+01PQ1up+01ip+01e!#7J+@Q1yp+01f!%[7%2DQ20O3S4sO2Q2!%@a$Ap!#bh,!%9D$>O1S4tO1S4uO1S4vO2!$0_'!s{7S!s{&w!s{&T!sx&!s[?1_Q1|O1S4x!sc&y!sc&N!sc+S4z!sf@37O1S4{!sf&|O2Q!sWB2]O1S4}!sW&~!t?%!#mN$!t|F6O1!s`%50!s`&_!%<o,!%?k02HO1S5!%<n$52!%6}$S53!s/'4O1S55!t==3\!t8&6O2Q1yQ2:!wj'56O2!#9z%!wM4X!s[&7!s[47!$d%+O!$-pWj!#qQ%i!#qQ3n!#qQ%mp+0!vi%kO3S58!sT&!#qQ,nO1Q58!$7~M!uW'hQ!zm4lO1Q!zU;iQ!zG1m!xI9iQ!z11!sM$S59!sP8|O2Q!sA:!y]0!t:<!yJ$!xa7iQ!xS1m!xS9iQ!xE1m!xE:!t'1j!v%2n!tm9j!v%2!sM$S5:!sP8!v%$!sA9!v%0!t:<!v%<j!v%2n!v%9j!v%2n!v%6!{FSn!{F&m!{F322!{F%21p+020p+01oO3S5;!sT&!{F,22O1Q5;!{FVl!wl120!vX9m!wl12!#3R%<!sP8!wl$!sA9!wl/!sk%!sM7!wl<m!wl121!wl9m!wl1!sM%!wl4!t%1n!uX22!uX%=!tS5n!uX&!sA9!uX02!uX9n!uX=n!uX22!uX9n!uX22!uX4!zDR22!zD%21!zD46!zD&5p+024p+023O3S5>!sT&!zD-6O1Q5>!zDU20!wC24!vV821!w@%!sM+5!sM<!wL0!sM<!wL;21!wL25!wL821!wL25!wL6!t#12!u826!ti92!u82!sM<!u8<2!u826!u892!u826!u82!y\S6!y\&5!y\4:!y\&9p+028p+027O3S5?!sT&!y\-:O1Q5?!y\V4!v{28!vT95!v{29!sM;!v{<5!v{29!v{95!v{29!v{4!s}16!tg2:!tg96!tg=6!tg2:!tg96!tg2:!tg0!xbS:!xb&9!xb4>!xb&=p+02<p+02;O3S5@!sT&!xb->O1Q5@!xbV8!vR2<!vR99!vR=9!vR2=!vR99!vR2=!vR2!s{1:!t>=:!t>2>!t>9:!t>2>!t>-!whS>!wh&=!wh4!%U'%2Ap+02!w^$?O3S5A!sT&!wh-BO1Q5A!whV<!v%==!v%2A!v%9=!v%2A!v%0!sy1>!sy2B!sy9>!sy2B!sy+!vzSB!vz&A!vz4F!vz&Ep+02Dp+02CO3S5B!sT&!vz-FO1Q5B!vzV@!ud2D!ud9A!ud2E!ud+p!#M@$v!t~%!tj%B!wo5C!#OM&_!#OM%C!}&$g035MS5D!tI&!}/7C!#S9,6O1S5E!sh&F!#7P%>Q2[p+02GO1Q3H!sp'2!srC3O1S5G!sr&H!t\'6eS5I!t\I14!t_$O1S5J!sm&K!sm'8=S5L!sm0!sj:5!#VF$5MO1S5N!sm&O!uP,W!uP&g039US5P!uU0!#<PX!%<3%2!%<332!%<3%2Jp+02!u|$HO3S5Q!sT&!z--KO1Q5Q!z-VEQ!xh&Q!xc%F!w,9FQ!xM4J!xM+G!xM;FQ!x7&Q!x2%G!t'<!wo%Q!wj%G!wj6FQ!wL4JO1Q!wG%G!wG3!t-1G!u35K!u3+H!u3;G!u32H!u39G!u32H!u36G!u35K!u3+H!u3/!yRS!%/h%2!%/h32!%/h%!#An$Mp+02LO3S5R!sT&!yR-OO1Q5R!yRVI!vv5M!vv+J!vv;J!vv2K!vv9J!vv2K!vv6J!vv5N!vv+K!vv1!t+1K!tS2L!tS9K!tS2L!tS6K!tS5O!tS+L!tS,!xIS!$|{%2!$|{32!$|{%2!x:$!~k$PO3S5S!sT&!xI-SO1Q5S!xIVM!v>2N!v>9N!v>2O!v>6N!v>5R!v>+O!v>/!t&1O!t&2P!t&6O!t&5S!t&+P!z@,!w@Q!$s}%2!$s}32!$s}%2Vp+02Up+02TO3S5T!sT&!w@-WO1Q5T!w@VQ!um2R!um6R!um5V!um+S!um'p!x}%M!$tt$!t`$1O!s0+P!s0+Q!t~-5!v/$!$h}'!sb'!$kx%B!s5,!&-w,=O1S5UO2S5V!|y'!sb&O!sb1!s5'Q!sO%!sQ$g03:mS5W!t$-!sN,!ts%X!ts+!s0$!v4$!uj%p+02UO3S5X!u/$g03<AS5YQ1wQ5XO1S5ZO1!s>%=TS5[!s;$!s6%>gS5\!s6-@;S5]!s6$g03ANS5^Q5Z!vg$!#YsYX!yZ&W!yZ4\!u9&[p+02Zp+02YO3S5_!sT&!yZ-\O1Q5_!$i4L!w{2Z!w{1Z!w?+!wh3Z!wh1Z!wh1!s}3[!s}1[!s}<[!s}1!sO1!x`+\!x`+\!x`+\!x`+!uy&!zU$!xG&_O1S5`!#yw$5[!s6$!s1$\!s1,]!s1%5^Q5`!x3_\!x3&[!x34`!x3&!w|$^p+02]O3S5a!sT&!x3-`O1Q5a!x3G!$0%-!w7/]!w71]!w7<^!w71^!w79_!w7+_!w7+_!w7+_!|q+!uL%p!wK$3S5b!wK0bO1S5c!wK,b!wK,b!wK,b!wK&c!wK1!t[-`!t[+`!t[+`!t[+!vZ&!tG/aO1S5d!tG,a!tG,a!tG,a!tG&d!tG,!xjS`!xj&_!xj4d!v?&cp+02bp+02aO3S5e!sT&!xj-dO1Q5e!}wJ!v2+b!v2+b!v2+b!v2+b!wg+!z'$`!tD$O3!vC/!sE%b!sJ,O3S5fO1S5g!vW,f!vW,f!vW,f!vW&g!vW/!wC+eO1S5h!sj,e!sj,e!sj,e!sj&!$cc%!wAUd!wA&c!wA4h!uR&gp+02fp+02eO3S5i!sT&!wA-hO1Q5i!wAK!vU-!x5$!tM%O3O1!uc+!sD%f!sI,O3S5j!uw,j!uw,j!uw%1w!s1$!u|,!vS%i!sZ,i!sZ,i!sZ,i!sZ'!vVSh!vV&g!vV4l!u5&kp+02jp+02iO3S5k!sT&!vV-lO1Q5k!vVK!v5'!wG$!t8$gO3!uV+!sB%j!sG,O3S5l!uj,l!uj,l!uj,!v9%k!sM,k!sM,k!sM%!v7Sl!v7&k!v7330!ts&op+02np+02mO3S5m!sT&!v7,30O1Q5!&#gJ!us+!so$!vw$k!v7+]!sB&n!sG,O3S5n!u],n!u]'!uw%m!s@,m!zP%!uuP30!uu&o!uu44!tY%33p+032p+031O3S5o!sT&!uu-4O1Q5!&qoJ!uY'31!tM$!st$!uu$!u<%!sB%2!sG,!|w%g03BaS5p!#5`'!tC$1O!s0+P!s0+Q!ta-!#D$%C<S5q!sG+Tg03DPS5r!sp&5!sp+5O!tB$3O3!sL%EcS5s!sL;2!sL'G6S5t!tP&!sB&4O2g03HIS5u!t_&!t%'!s`&!~U%S5v!#=q&!x>$!tr$!xy'r!u_7!tG,Q!th+!sG4!#NK%!tc+!s=&3O2Q!t^+!sr'!sV&!#7w&S5w!w%,!ui0!uW,!uH,!wt&4p!uP/5!uG%g03I]!wrKp!y~27fAO4Q5w!v4,!x?$v!{DS5!{D%34!{D49!u2&8p+037p+036O3S5x!sT&!{D-9O1Q5x!{DK!t{$6!x128!uv+8!ub%6!x12!sG45!x12!s=&7!x1/!sr'!sV&!#9@,!tF'9!s}+9!sf'!tF1!sG46!tF2!s=&8!tF/!sr'!sV&!#:+U39!w^&8!w^4=!w^&<p+03;p+03:O3S5y!sT&!w^-=O1Q5y!w^K!v1';!uh+;!u=%9!v12<!sG+<!sG1!v1'!s=&;!v1/!s:&:!sV&!wO+!s{'=!s{+=!sP&!s{2!s=&<!s{/!s:&!u{'!w+U=!w+&<!w+4!&I0%3@p+03?p+03>O3S5z!sT&!w+-AO1Q5z!w+K!uf'?!uf+?!uO'!uf1@!s=%?!uf/!s:&>!u1$!#[<&!sX+A!sD%@!sX/!s:&!u7'!v>SA!v>&@!v>4E!v>&Dp+03Cp+03BO3S5{!sT&!v>-EO1Q5!%]%J!uC+C!u/%B!uC/D!s:&!uO%3p+02<Q3!tU$Ep!up&1T!uE%g03K5g03KLS5|!s9%O2g03KlS5}!s6%!t]$4g03LLO3S5~!&R]$!t7$!&R`'p+03I!$@-%S60f1!&Re%3M]S61Q1?!#sK'!sM$1^Q18f2O2S6!#8}$!#89%i2>1opB112>i2?1r!s1$?Q1T!tB,A!tB0F!tB+3!$IA,aO1S64O1O1S65!tX$!w&&FO1!#L1$!su1!sc%4tO1S66!sV%2>!$:7$!t0$2wO2!s^=!$G3'2FO1S67O1!tH%8!sp%3d!ss1!#sJ$!&bI%69O2!tb?!t#%5M!sS%:O1S6;!to&3!$HQ3!s/$!$HO$O1S6!$$a$!s1$=O1S6>!u9F32O1S6?O1S6@!sa%A!v^&!&_e-!$Iw-!s;-38!t@'!s$3S6B!tK=2|O1S6C!t6%54!sO=39O1S6D!uv&j!#3$%!wg$X!wg?2PO1S6E!xG61!&bt1!s%/}!u=7F!t6?6@O1S6G!tn,!z2'Q3!tnA{O1S6H!tn92}O1S6I!sf<5U!s^635!tv@!xN$J!s^7<!s^<2L!sV66!t6%!sS5S!w3@4Q1`O1S6K!vu'LO2O5!#Dh&!s$5!#75RF!#75%E!#753J!#75%Ip+03Hp+03GO3S6M!sT&!#75,JO1Q6M!#dEJ!tY$!#5q-FQ!#4U-K!#4U%!#5n%Q!#5i1KO1Q!#5_0!#5Z$!#5U5D!w$$0Q!#5-0I!#3J3!sN+!#4~2I!#4~8!sV+!#4d5IO1Q!#4W7!s[+!#4B%!#3i3!sG+!#3L%!~e4!sG+!~];!sG+!~U3I!~U9!sV+E!un6!}u6!sV+!}m3I!}m9!sV+H!t-7I!sV<!}]4I!}]9!t-+J!sV7<!sV<!}U4I!}U6!sS+S!sS7!};D!tE-EQ!{E/J!#<t'N!zW2J!yJ4!s`$6N!zW5J!zW9!sV+!zW6J!zW;!s[+!zW;!sG+!zW;!sG+!zW;!sG+!zW3J!zW9!sV+E!un6!zW6!sV+!zW3J!zW9!sV+H!t-7I!sV<!zW4J!zW9!t-+J!sV7<!sV<!zW4J!zW6!sS+S!sS7!zW@!#8jRJ!#8j%I!#8j3N!#8j%Mp+0!#GT$KO3S6O!sT&!#8j,NO1Q6O!#8jI!u[+GQ!|B/L!|B&!|?2L!{24H!s]0M!|y+P!|Q5M!|Q9!sh$6P!|Q8M!|Q;!s[+!|Q;!sG+!|Q;!sG+!|Q;!sG+!|Q3M!|Q9!sV+E!un6!|Q6!sV+!|Q3M!|Q9!sV+H!t-7I!sV<!|Q4M!|Q9!t-+J!sV7<!sV<!|Q4M!|Q6!sS+S!sS7!|QB!tC-IQ!z,/N!z,+Q!z,5N!z,9!sh$6Q!z,8N!z,;!s[+!z,;!sG+!z,;!sG+!z,;!sG+!z,3N!z,9!sV+E!un6!z,6!sV+!z,3N!z,9!sV+H!t-7I!sV<!z,4N!z,9!t-+J!sV7<!sV<!z,4N!z,6!sS+S!sS7!z,>!#7VRN!#7V%M!#7V3R!#7V%Qp+03Pp+03OO3S6R!sT&!#7V,RO1Q6R!#7VRKQ!{p/P!#7V'!{m3P!{m9L!se0Q!|W+S!|#8Q!|#;!sm$6S!|#=!sG+!|#;!sG+!|#;!sG+!|#3Q!|#9!sV+!|#3Q!|#9!sV+!|#3Q!|#9!sV+H!t-7I!sV<!|#4Q!|#9!t-+J!sV7<!sV<!|#4Q!|#6!sS+S!sS7!|#@!tA-MQ!yS/R!yS+T!yS8R!yS;!sm$6T!yS=!sG+!yS;!sG+!yS;!sG+!yS3R!yS9!sV+!yS3R!yS9!sV+!yS3R!yS9!sV+H!t-7I!sV<!yS4R!yS9!t-+J!sV7<!sV<!yS4R!yS6!sS+S!sS7!yS<!#6RRR!#6R%Q!#6R3V!#6R%Up+03!tH$SO3S6U!sT&!#6R,VO1Q6U!#6RROQ!{>/T!#6R'!{;6T!{;;P!sj0U!|&+V!{M=!sY$6V!{M=!sG+!{M;!sG+!{M3U!{M9!sV+!{M3U!{M9!sV+!{M3U!{M9!sV+H!t-7I!sV<!{M4U!{M9!t-+J!sV7<!sV<!{M4U!{M6!sS+S!sS7!{M>!t?-QQ!xt/V!xt+W!xt=!sY$6W!xt=!sG+!xt;!sG+!xt3V!xt9!sV+!xt3V!xt9!sV+!xt3V!xt9!sV+H!t-7I!sV<!xt4V!xt9!t-+J!sV7<!sV<!xt4V!xt6!sS+S!sS7!xt:!#5ARV!#5A%U!#5A3Z!#5A%Yp+03Xp+03WO3S6X!sT&!#5A,ZO1Q6X!#5ARSQ!z_/X!#5A'!z\;T!sV0Y!{7+Y!zn=!sY$6Y!zn=!sG+!zn3Y!zn9!sV+!zn3Y!zn9!sV+!zn3Y!zn9!sV+H!t-7I!sV<!zn4Y!zn9!t-+J!sV7<!sV<!zn4Y!zn6!sS+S!sS7!zn<!t=-U!xQ0Z!xQ+Z!xQ=!sY$6Z!xQ=!sG+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+H!t-7I!sV<!xQ4Z!xQ9!t-+J!sV7<!sV<!xQ4Z!xQ6!sS+S!sS7!xQ8!#4?RZ!#4?%Y!#4?3^!#4?%]p+03!t]$[O3S6[!sT&!#4?,^O1Q6[!#4?RW!z<0\!#4?'!z9;X!sV0]!zl+\!zK=!sY$6\!zK5]!zK9!sV+!zK3]!zK9!sV+!zK3]!zK9!sV+H!t-7I!sV<!zK4]!zK9!t-+J!sV7<!sV<!zK4]!zK6!sS+S!sS7!zK:!t;-Y!x-0^!x-+]!x-=!sY$6]!x-5^!x-9!sV+!x-3^!x-9!sV+!x-3^!x-9!sV+H!t-7I!sV<!x-4^!x-9!t-+J!sV7<!sV<!x-4^!x-6!sS+S!sS7!x-6!#3QR^!#3Q%]!#3Q3b!#3Q%ap+03`p+03_O3S6^!sT&!#3Q,bO1Q6^!#3QR[!yq0`!#3Q'!yn;\!sV0a!zI+_!z$5a!z$9!sh$6_!z$5a!z$9!sV+!z$3a!z$9!sV+H!t-7I!sV<!z$4a!z$9!t-+J!sV7<!sV<!z$4a!z$6!sS+S!sS7!z$8!t9-]!wc0b!wc+`!wc5b!wc9!sh$6`!wc5b!wc9!sV+!wc3b!wc9!sV+H!t-7I!sV<!wc4b!wc9!t-+J!sV7<!sV<!wc4b!wc6!sS+S!sS7!wc4!~cSb!~c&a!~c4f!~c&ep+03!sJ$cO3S6a!sT&!~c-fO1Q6a!~cS_!yN0d!~c+!yK3d!yK9`!se0e!z5+b!y]5e!y]9!sh$6b!y]5e!y]9!sV+H!t-7I!sV<!y]4e!y]9!t-+J!sV7<!sV<!y]4e!y]6!sS+S!sS7!y]6!t7-a!w10f!w1+c!w15f!w19!sh$6c!w15f!w19!sV+H!t-7I!sV<!w14f!w19!t-+J!sV7<!sV<!w14f!w16!sS+S!sS7!w12!}fSf!}f&e!}f4j!}f&ip+03!s8$gO3S6!sT'!}f-jO1Q6d!}fSc!xt0h!}f+!xq3h!xq9d!se0i!y[+e!y'5i!y'9!sh$6e!y'5i!y'9!sV'!y'4i!y'9!t-+J!sV7<!sV<!y'4i!y'6!sS+S!sS7!y'4!t5-e!vW0j!vW+f!vW5j!vW9!sh$6f!vW5j!vW9!sV'!vW4j!vW9!t-+J!sV7<!sV<!vW4j!vW6!sS+S!sS7!vW0!|ZS!%pp%3!%pp33!%pp%3mp+03!vy$kO3S6g!sT&!|Z-nO1Q6g!|ZSg!xB0!%ph&!x?5l!x?9h!se0m!y%+h!xQ5m!xQ9!sh$6h!xQ5m!xQ9!sV'!xQ4m!xQ9!sV'!xQ4m!xQ6!sS+S!sS7!xQ2!t3-i!u}0n!u}+i!u}5n!u}9!sh$6i!u}5n!u}9!sV'!u}4n!u}9!sV'!u}4n!u}6!sS+S!sS7!u}-!{NS!%px%3!%px34!%px%41p+040p+03oO3S6j!sT&!{N,42O1Q6j!{NSk!wh/40!{N+!we2!s@$!we6l!se01!xO+k!ww4!sC$!ww6!sh$6k!ww4!sV%<!sV<!ww3!sV$!ww3!sS+S!sS7!ww0!t1-m!uK02!uK+l!uK52!uK9!sh$6l!uK52!uK9!sV'!uK42!uK6!sS+S!sS7!uK+!zBR4!%pv%4!%pv34!%pv%45p+044p+043O3S6m!sT&!zB-6O1Q6m!zBSo!w604!zB'!w344!w3840!se05!wu+n!wE55!wE8!sh%6n!wE55!wE5!sS,S!sS7!wE-!t/-1!tq06!tq+o!tq56!tq9!sh$6o!tq56!tq6!sS+S!sS7!tq&!y6S!%pP%4!%pP34!%pP%49p+048p+047O3S6p!sT&!y6-:O1Q6p!y6R43!v\08!#4R'!vY38!vY94!se09!wC+q!vk59!vk6!se$6q!vk59!vk0!t?-5!t?0:!t?+r!t?5:!t?6!se$6r!t?5:!t?+!x&S!%op%4!%op34!%op%4=p+04<p+04;O3S6s!sT&!x&->O1Q6s!x&S7!v&0<!x&'!v#4<!v#68!sb0=!sb+!v63=!v6+fn!$xg'!t~$1O!s0&!uO&Q!%EA'5P!tD&!x&%!s;&D!s;01!&@}$>!sS,!sH1!t5$?!%VO&!&?-%H!s~63U!s~9!sS+!sH1O!s~0!sT%3f!sQ'!tE2!t3%!sf+!'U/$!sp&2=!s5,!s}-2!tj,j!sG-!tR/!u=2!v@,L!t+-B!s5,Q2b!s}/M!%Yf$!sO-!s5'!%Sw%!sn-!s$9!{HS?!{H&>!{H4C!{H&Bp+04!y`$@O3S6t!sT&!{H-CO1Q6t!{HJ!y]/>!y]7?!y]:?!y]+?!y]-B!y]7?!y]7?!y]:?!x1+?!y]-B!y]7?!y]+B!y]7?!y]+?!y]1!%&J'!s^$!y]6!tR3!u=2!y]2?!y]1?!y]<?!y]1?!y]2?!y]?!w[1@!w[:@!w[+@!w[-C!w[7@!w[7@!w[:!+J#'!sH'O!s~0!w[/!+I0'4C!w[7@!w[+@!w[1@!w[+C!w[9!tR3!u=2!w[2@!w[1@!w[<@!w[1@!w[2@!w[;!~8S!+G]%4!+G]34!+G]%4Fp+04Ep+04DO3S6u!sT&!~8-GO1Q6u!~8Q!x|$B!yF:C!yF+C!yF-F!yF7C!yF7C!yF:!+C-'!sH'O!s~0!yF/!+A/'4F!yF7C!yF+C!yF1C!yF+F!yF9!tR3!u=2!yF2C!yF1C!yF<C!yF1C!yF2C!yF=!wD4D!wD+D!wD-G!wD7D!wD7D!wD:!+=S'!sH'O!s~0!wD/!+<\'4G!wD7D!wD+D!wD1D!wD+G!wD9!tR3!u=2!wD2D!wD1D!wD<D!wD1D!wD2D!wD9!}bS!%~B%4!%~B34!%~B%4Jp+04!tQ$HO3S6v!sT&!}b-KO1Q6v!%&6J!y/1F!y/+F!y/-I!y/7G!y/7G!y/:G!w[+G!y/-J!y/7G!y/+J!y/7G!y/+G!y/1G!y/+J!y/9!tR3!u=2!y/2G!y/1G!y/<G!y/1G!y/2G!y/;!vl1H!vl7H!vl:!+4Q'!sH'!um$K!vl7!+3Z'4K!vl7H!vl+H!vl1H!vl+K!vl9!tR3!u=2!vl2H!vl1H!vl<H!vl1H!vl2H!vl7!|sS!&%c%4!&%c34!&%c%4!vO$Mp+04LO3S6w!sT&!|s-OO1Q6w!#;WO!v@%J!xW7K!xW:!+1S'!sH'!wX$N!xW7!+/T'4N!xW7K!xW+K!xW1K!xW+N!xW9!tR3!th+!xW8K!xW1K!xW<K!xW1K!xW2K!xW9!vU1L!vU:!+,G'!sH'!uV$O!vU7!++P'4O!vU7L!vU+L!vU1L!vU+O!vU9!tR3!th+!vU8L!vU1L!vU<L!vU1L!vU2L!vU5!|+S!&,F%4!&,F34!&,F%4Rp+04Qp+04PO3S6x!sT&!|+-SO1Q6x!|+Q!vJ$N!x@:O!vl+O!x@-R!x@7!+$G'4R!x@7O!x@+O!x@1O!x@+R!x@9!tR3!th+!x@8O!x@1O!x@<O!x@1O!x@2O!x@7!v>4P!tj+P!v>-S!v>7!+#h'4S!v>7P!v>+P!v>1P!v>+S!v>9!tR3!th+!v>8P!v>1P!v><P!v>1P!v>2P!v>3!{VS!&1\%4!&1\34!&1\%4Vp+04!uO$TO3S6y!sT&!{V-WO1Q6y!#BQR!v?%R!vU+R!x%-U!x%7S!x%+V!x%7S!x%+S!x%1S!x%+V!x%9S!tR+S!x%-S!x%:S!x%1S!x%<S!x%1S!x%2S!x%5!uf1T!uf+W!uf7T!uf+T!uf1T!uf+W!uf9T!uf+T!uf-T!uf:T!uf1T!uf<T!uf1T!uf2T!uf1!zgS!'}6%4!'}634!%v}%4Zp+04Yp+04XO3S6z!sT&!zg-[O1Q6z!zgP!wQ%V!wQ+Y!wQ7W!wQ+W!wQ1!&8|'4Z!wQ9W!wQ+W!wQ-W!wQ:W!wQ1W!wQ<W!wQ1W!wQ2W!wQ3!uE1X!uE+X!uE1!&9N'4[!uE9X!uE+X!uE-X!uE:X!uE1X!uE<X!uE1X!uE2X!uE/!ynS!'{g%4!'{g34!'{g%4^p+04]p+04\O3S6{!sT&!yn-_O1Q6!+BLK!w0-Z!w0+Z!w01Z!w0+]!w09[!w0+[!w0-[!w0:[!w01[!w0<[!w01[!w02[!w01!ta1\!ta+\!ta-\!ta:\!ta1\!ta<\!ta1\!ta2\!ta,!xiS!'zD%4!'zD34!'zD%4bp+04ap+04`O3S6|!sT&!xi-cO1Q6|!#CrM!vL'^!vL+^!vL-^!vL:_!vL1_!vL<_!vL1_!vL2_!vL/!t44`!t41`!t4<`!t41`!t42!&>m'!wXS!'x|%4!'x|34!'x|%4fp+04ep+04dO3S6}!sT&!wX-gO1Q6}!}CP!uw+b!uw1b!uw<c!uw1c!uw2!&=A'g03NGS6~!sA,d!sz$!'S^D!'jR@g03NnS70Q!'_v,!'SG92BQ!'5@'DO!'SD'S71!tSb!'W~-bO2S72!tYD!v`$!sS%3!tW,4O5!w:,!v>%!v{%!vq/e!w8%cO2!&&T'OUS75!sH4!,e#$DO2S76!xK0f!sF/!t$-!&=<%!%c_'000Q4ZQ2gg03P=S77!sQ,hO1f1O3pB0000i2@2Ha!yc$@!sW%!uW'C!sX0!t'012@Q!u'%!u}%8Q76Q73!te'c!tV1S79!t$&!tT%2b!tM,!tG%S7:!tJ1cO2S7;!t>/S7<!}%'GQ4^Q4;Q4_Q4`!s5$aQ1GQ3OO2S7=!s:1=O2S7>Q4cO3O3Q!'Ja;PaS7?!s]$fQ1Gf2O2S7@f1!s5&3O2O4S7A!'D=C!'K2TQ!'K,%!,sf%2S7BQ70Q!zD+S7C!'D@+!snF4!sn+DQ70g03Q?S7!'iC&1?O3S7F!']E&8!t$,!'F]P!'KoD70Q7D!'^U,!t6Y!}oE7B!vF+GQ7C!t9/!u2`!vB'S7HO7S7IO8O8!'H]Bi2A4__x!#7?$Ai2B4__x3!s4$BS7J!z|,2Bf!~|%S7KQ2Bf3!{V&L!&8i+4p!sL$f3!#7]/f3O2S7M!sZ&!#7y'7MQ7L!}%1!'Ir-!s+$A!s+$BS7Nf0!~90jO1O2!s2,!#8Y%jO1f5f6f7O6!'OK&C6__sat!#5F$Ci2D!s6%1!s6$Di2E!s6%!'Jy$Ei2F!s6%3!s6$F!s+$9!#9w2d!#9w0dO!,p,&p+01]!&1|'4h!#Dw'h!$45$f!#S_,g03QbS7O!~N$E!#5b'!sa&i!#T30!sM&J!sM-O!sM0!tm$g03S4S7P!sL-!s@,TOS7Q!s@0!#Ud'!sX+Q!sH0N!t08UkS7R!t08WGS7S!t0:!sX'Q!sH0!u:1!#?~$48Q2Bf0!tM&!xV$!#>A-2~!vO,i!#8`$S7T!wU%7TQ4v!#8@+i2G1i!yW$G!t,6O!t,?J!t,0U!t,&U!t,0!t$-!uz,XdS7V!uX,2BQ!s5+!,w<73Z@S7W!sW1W!sW@[]S7X!sW1X!sW52=Q3eg03]6S7Y!sT1!s5'!+dt1!s$3!#DmRi!#Dm%h!#Dm3m!#Dm%lp+04k!w=%3S7Z!sT&!#Dm,mO1Q7Z!#UzO!|O/i!zv-k!|O=j!z;-l!{E0!{p&j!{@0!{{&j!|E:j!|E+j!tM-!s~3R!s~7S!s~:!sS'!sH1!t~1!|;7m!|;?l!{4'!,xl%7[!{4;!|66m!|6?!t$+\!t$&\!|6B!{z&j!|11j!{X8!{u&j!|+1!sR;X!sR1X!sR5!|#$!{k&j!{z1j!{zF!yf7k!wf-m!yf7k!yf7k!yf:k!yf+k!yf-m!yf7k!yf7k!yf:k!yf+!t~8!yf7n!yf?m!xd']!vb&]!yfNn!yf?!t$+^!t$&^!yfIk!yf1k!yf?k!yf1k!yf?k!yf1k!yf<k!yf1k!yfB!#6`Rm!#6`%l!#6`25!&RA%50p+04o!w#%3S7_!sT&!#6`+51O1Q7_!#6`V!wa'!yQ+o!{Q7n!{Q7n!{Q:n!{Q+n!{Q,50!{Q7n!{Q7n!{Q:n!{Q+n!t~,!s~,!{Q651!{Q>50!zO'`!xM&`!{QM!t$<J!t$0!-,y%7a!{QIn!{Q1n!{Q?n!{Q1n!{Q?n!{Q1n!{Q<n!{Q1n!{QD!y=1o!y=7o!y=:o!y=+o!y=-1!y=7o!y=7o!y=:o!y=+o!y=-1!y=?2!y=?1!x;'!#Y8%7b!y=N2!y=?!t$+c!t$&c!y=Io!y=1o!y=?o!y=1o!y=?o!y=1o!y=<o!y=1o!y=@!#5fQ51!#5f$50!#5f35!#5f%4p+053!v}%3S7!sT'!#5f,5O1Q7d!$+]O!zS$!~5%Q!{$1!x3%Q!{$452!{$'!sH'!yc$4!{$6!si,!{$-!s~7!sS'!sH1O!s~0!{$75!{$?4!y~'!-8r%7e!{$N5!{$?!t$+!-93%7f!{$H!uN&!{$'!ug$!{$;!sR-W!sR?X!sR1X!sR5!{$-!sO-!s5'!{$@!x~13!x~:3!x~+3!x~-5!x~73!x~73!x~:3!x~+3!x~-5!x~?6!x~?5!w|'g!uz&g!x~N6!x~?!t$+h!t$&h!x~I3!x~13!x~?3!x~13!x~?3!x~13!x~<3!x~13!x~>!#4~R!&lu%5!&lu35!&lu%58p+057!v{%3S7i!sT&!#4~,9O1Q7i!#4~P!zG$5!zi:6!zi+6!zi-8!zi76!zi76!zi:6!zi+6!zi-8!zi?9!zi?8!yg'j!we&j!ziN9!zi?!t$+k!t$&k!ziI6!zi16!zi?6!zi16!zi?6!zi16!zi<6!zi16!zi@!xg47!xg+7!xg-9!xg77!xg77!xg:7!xg+7!xg-9!xg?:!xg?9!we'l!uc&l!xgN:!xg?!t$+m!t$&m!xgI7!xg17!xg?7!xg17!xg?7!xg17!xg<7!xg17!xg<!#4PR!&ug%5!&ug35!&ug%5<p+05;!vy%3S7n!sT&!#4P,=O1Q7n!$?WR!zR%9!zR+9!zR-;!zR7:!zR7:!zR::!zR+:!zR-<!zR?=!zR?<!yP'o!wN&o!zRN=!zR?!t$+p!t$&p!zRI:!zR1:!zR?:!zR1:!zR?:!zR1:!zR<:!zR1:!zR>!x71;!x77;!x7:;!x7+;!x7-=!x7?>!x7?=!w5'q!u3&q!x7N>!x7?!t$+r!t$&r!x7I;!x71;!x7?;!x71;!x7?;!x71;!x7<;!x71;!x7:!#3aR!&~D%5!&~D35!&~D%5@p+05?!vw%3S7s!sT&!#3a,AO1Q7s!#A3P!yM$=!yz7>!yz:>!yz+>!yz-@!yz?A!yz?@!xx't!vv&t!yzNA!yz?!t$+u!t$&u!yzI>!yz1>!yz?>!yz1>!yz?>!yz1>!yz<>!yz1>!yz<!wx1?!wx:?!wx+!%%U,!vY$!wx<B!wx?A!vv'v!tt&v!wxNB!wx?!t$+w!t$&w!wxI?!wx1?!wx??!wx1?!wx??!wx1?!wx<?!wx1?!wx8!~rS!'-x%5!'-x35!'-x%5Dp+05C!vu%3S7x!sT&!~r-EO1Q7!$`^P!yA%A!yc:B!yc+B!yc-D!yc?E!yc?D!xa'y!v_&y!ycNE!yc?!t$+z!t$&z!ycIB!yc1B!yc?B!yc1B!yc?B!yc1B!yc<B!yc1B!yc:!wa4C!wa+!%%x,!vB$!wa<F!wa?E!v_'{!t]&{!waNF!wa?!t$+|!t$&|!waIC!wa1C!wa?C!wa1C!wa?C!wa1C!wa<C!wa1C!wa6!~DSE!~D&D!~D4I!~D&Hp+05G!vs%3S7}!sT&!~D-IO1Q7}!#JsS!yL$E!yL+E!yL-G!yL?I!yL?H!xJ'~!vH&~!yLNI!yL?!t$'80!t$%80!yLIF!yL1F!yL?F!yL1F!yL?F!yL1F!yL<F!yL1F!yL8!w19J!w1?I!v/'!t,&81!w1NJ!w1?!t$+2!t$&2!w1IG!w11G!w1?G!w11G!w1?G!w11G!w1<G!w11G!w14!}USI!}U&H!}U4M!}U&!s'$K!vq%3S83!sT&!}U-MO1Q83!}UK!xt6L!xt?K!wr'4!wr&4!xtNM!xt?L!t$'5!t$&5!xtIJ!xt1J!xt?J!xt1J!xt?J!xt1J!xt<J!xt1J!xt6!v,9N!v,?M!v,'6!v,&6!v,IK!v,1K!v,?K!v,1K!v,?K!v,1K!v,<K!v,1K!v,2!{ySM!{y&L!{y4Q!{y&Pp+05!vo&3S87!sT&!{y-QO1Q87!{yY!t#$P!wp?O!wp'8!wp&8!wpIN!wp1N!wp?N!wp1N!wp?N!wp1N!wp<N!wp1N!wp4!u%4O!u%1O!u%?O!u%1O!u%?O!u%1O!u%<O!u%1O!u%0!yqSQ!yq&P!yq4U!yq&Tp+05Sp+05RO3S89!sT&!yq-UO1Q89!$dsR!v]%Q!vl1Q!vl?R!vl1R!vl?R!vl1R!vl<R!vl1R!vl2!tS4S!tS1S!tS?S!tS1S!tS<S!tS1!-#}+!x?UU!x?&T!x?4Y!x?&!tZ$!u3$VO3S8:!sT&!x?-YO1Q8:!x?T!sz$U!v>1U!v>?V!v>1V!v><V!v>1V!v>0!s}4W!s}1W!s}<W!s}1W!s}+!w;SY!w;&X!w;4!'qM%5\p+05[p+05ZO3S8;!sT&!w;-]O1Q8;!w;T!uY$Y!uh1Y!uh<Z!uh1Z!uh+g03^!~C$]!t|2!sv$p!#XI&@O7!uw$!+:x+5Y!,#@-Q!/[G$2DO2dO3O!+;7$!%j4%5!&Yl&!#LX'!sl7S!sl-S!sl/T!si&!sd?4x!sd,4x!sd/N!sd+S8<!sg>{!sg-{!sg'!sX@}!sX-}!tA-!xD+!u#92<!+Z-8!v$,_!v$-_!t#-!wP%Z!v$A5E!sd,5E!v$/!+In%!wT$3H!sq'!w[@5G!ss-G!/`e$8=O!+EC+!t\DJ!sg-J!sg&>O!+Aj+!sg,!sd7N!sd-N!uB2W!uB'!#A:$!uB+O2!s$5!tm3Z!,#>35^!zb>Z!+wM05^!uk9Z!+pV0!sM%S8?!sP8|O2Q!sA:!+e%-!t:=!+`f:5Z!+U}05[!sh<!+Ox1!uz$!y0%[!y0;Z!+K30!t'>!+G@-!sM,!sJ1!+G@1!tO$!x=%[!x==!#7JR!&\O%5!&\O35!&\O%5ap+05`p+05_O3S8@!sT&!#7J,bO1Q8!+j@U5\!z$5`!z$>]!z$2a!v}9]!z$2!sM$S8A!sP8!z$$!sA9!z$0!t:<!z$<]!z$2^!sh<!z$3a!z$+^!z$;]!z$2!t'=!z$0^!z$6]!z$5a!z$+^!z$?!t:1^!wd2b!ta9^!wd2!sM$S8B!sP8!wd$!sA9!wd0!t:<!wd<^!wd2_!sh<!wd3b!wd+_!wd;^!wd2!t'=!wd0_!wd6^!wd5b!wd+_!wd;!~dS!&\P%5!&\P35!&\P%5ep+05!sJ$cO3S8C!sT&!~d-fO1Q8C!~dV`!yO2d!vL9a!yO2e!yO%D!sP8!yO$!sA9!yO0e!t:;!yO<a!yO2b!sh<!yO3e!yO+b!yO;a!yO2!t'=!yO0b!yO6a!yO5e!yO+b!yO=!t81b!w;2f!w;%E!tb5b!w;&!sA9!w;0f!uL9b!w;=b!w;2c!sh<!w;3f!w;+c!w;;b!w;2!t'=!w;0c!w;6b!w;5f!w;+c!w;9!}bS!&\L%5!&\L35!&\L%5ip+05!s8$gO3S8F!sT&!}b-jO1Q8F!}bVd!x~2h!vJ9e!,-m0!+J$%!sM7!y/0!sM<!y/<e!y/2f!sh<!y/3i!y/+f!y/;e!y/2!t'=!y/0f!y/6e!y/5i!y/+f!y/;!t61f!vs2!,Mr85f!vs2!sM<!vs<f!vs2g!sh<!vs3j!vs+g!vs;f!vs2!t'=!vs0g!vs6f!vs5j!vs+g!vs7!|zS!&\l%5!&\l35!&\l%5mp+05!w-$kO3S8G!sT&!|z-nO1Q8G!|zVh!x^2l!vH9!,MB15m!sM;!x^<i!x^2j!sh<!x^3m!x^+j!x^;i!x^2!t'=!x^0j!x^6i!x^5m!x^+j!x^9!t41!,Mc15!,Mc85!,Mc<5j!vJ2k!sh<!vJ3n!vJ+k!vJ;j!vJ2!t'=!vJ0k!vJ6j!vJ5n!vJ+k!vJ5!|$S!&]F%5!&]F36!&]F%61p+060p+05oO3S8H!sT&!|$,62O1Q8H!|$Vl!x516!,O@85!,N+<5m!x52n!sh<!x5261!x5+n!x5;m!x52!t'=!x50n!x56m!x54!tO$!x5%n!x57!t21!,NM<5n!uy2o!tt9n!uy52!uy+o!uy;n!uy2!t'=!uy0o!uy6n!uy52!uy+o!uy3!{-R6!&^2%6!&^236!&^2%65p+064p+063O3S8I!sT&!{--6O1Q8I!{-U60!wd<61!wd162!v_861!wd55!wd'!sZ$2!s\:!wd/!t'>!wd/!sM,!sJ1!wd35!wd'!tO,!z]:62!u\23!tW92!u\56!u\+3!u\;2!u\2!t'=!u\03!u\62!u\56!u\+3!u\1!z@S!&_<%6!&_<36!&_<%69p+068p+067O3S8J!sT&!z@-:O1Q8J!z@V4!wG2!,VN865!wG59!wG+6!wG;5!wG26!t'<!wG06!wG65!wG59!wG+6!wG3!t-16!u35:!u3+7!u3;6!u327!u396!u327!u366!u35:!u3+7!u3/!yRS!&`d%6!&`d36!&`d%6=p+06<p+06;O3S8K!sT&!yR->O1Q8K!yRV8!vv5<!vv+9!vv;9!vv2!,U`869!vv2:!vv69!vv5=!vv+:!vv1!t+1:!tS2;!tS9:!tS2;!tS6:!tS5>!tS+;!tS,!xIS!,R7%6!,R736!,R7%6Ap+06@p+06?O3S8!x]%!xI0BO1Q8L!xIV<!v>2=!v>9=!v>2>!v>6=!v>5A!v>+>!v>/!t&1>!t&2?!t&6>!t&5B!t&+?!z@,!w@Q!,RU%6!,RU36!,RU%6Ep+06Dp+06CO3S8M!sT&!w@-FO1Q8M!w@V@!um2A!um6A!um5E!um+B!um,!-6#/!sI$!0qQ/!s;+JO3!000,H!u6'3_O3O1p+06?!sB41IO3S8N!-]3&IQ1G!si+f0!sa'B0123S8O!se'!0\%0!+\++O1S8PQ1_Q6=O1S8QO3g03_hS8RQ1GQ8P!ws%p-0f0g03`DS8Sg03`aS8T!s;$Q2gQ8SQ8Si2H1pn0112H0003100!-'x'S8UQ8S!sB$30003001012H!s'$i2I1e!t|$IQ20Q8Qf0O6Q!t3$aFQ8Sf0O2S8Vi2J2H!%ay$J!sT$9!vU-I!uk&e!vD&G!-FR,=!-Hw,!vb-JO3S8W!vb'JQ!vG0!+^<052O1S8X!vO/YQ8QO3Q!vB&Y!vB-!v&$T!s1B!vQ$!vI;Z!sB2!vG'00!s?D!v{4!vv6Q8V!vd:J!vdC!-I09!z}2E!z}+Q1EQ8NQ8W!sI3GO!->a%!{H$@!sB5I!-eR+!{E3!s^&!{E&[!sb&8PQ54!wX,P!wX;U!zj%!ve\54!veDI!tq&!ve'H!zK@G!~c'!zH,!uJ+Y!uJ0!y|4Z!t~iJ!t~C!xeIF!xB+g03aep+06C!#s[$6HO1Q2p!#_0$!s3%\!s0&O2!uz$Q2q!s7&p+05GO6!&y|'6CQ2>!sm-1_!+i:$8\O2Q3>g03c1S8]!vh&O5Q1!$<&&3_!uF,O2Q2=!s5,g03dIS8^!#@+'!$9H&!so%!&VD'!s5+!$9H%S8_!sU,2!-Q`%!sU,!s5+Q2L!t%43i!sR1i!t%1!sR1b!sR1b!sR;2Mg03e^S8`!u-1!s5'!,BX,!sW-g6S8a!sW1!s5'!$@g5g03hOS8!ta1!s5+!sW/!-\d'Z!sC+!-Cl,S!s>,!wU%!sM-_!#J[,!tE,ihS8c!tE1c!uO@kAS8d!sW1d!sW@lZS8e!sW1e!sW@n3S8f!sW1f!vY@oKS8g!sW1g!t0?40cS8h!sW1h!sW@2=S8!yr1!s5+!sW93WS8j!sW1j!sW4g0450S8kp-0g046JS8l!sJ'!$SM,3@O!{}$mQ2gQ2gi2K1xi2L3ofsn0112K!#6`&L0!%z=%!sx'7eS8n!sx'!sf'!sZ:!u2-9AS8o!u21o!uc@:\S8p!sW1p!sW@<8S8q!sW1q!sW@=QS8r!sW1r!sW@>iS8s!sW1s!sW@@BS8t!sW1t!sW@AZS8u!sW-=Q!s5+!wy&!xP%C2S8vQ30!sB+:!s0+A!se'!#K>'Gg04DES8w!sJ'1!/''-!tL%3e!/2Q$!tx,!s5+!#4j74E]S8x!uQ1x!uQ6!tM&G4S8y!sv+!#3b%1!$Zw/!%dX%Cp+06IO1O2S8z!sm'!tC$!$[&&!sH$J!$[&&!$tL%8!$tL:!#;2'!#40+2MO3O1S8|!t%&!#3@$IO1!sJ&!/v;'!#42$!s?2!t1'Q1TQ8|!#4Y+!sf3!tD&e!t|&!sL&JO!0S&'!sm&!to&Bg04HLS8}O1g04IXS8~!t~'4lQ8}O1!#Bv$!s|%z!&'V%!#70$!tf%!1+{'!s$c!y%,!#<5$!0%^'!s5+!y%&p+03B!sT'!#=K&!$eT%=!s5,Q!#=F;K!t$1K!z'8!#=4%!sR+!s5+!#=C<!sR,i!s~;!#=C'!sR,b!tR>!#=/$!t~,!s5'!}}6!#=&%!sR,!s5'!$Vz68!tR1!s5+!#=4<K!#=49!sj&=!sM/!#=45!zb&!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!sR8j!sR1j!sR58kp-0Q!#<Z$K!#;`D!sU&n!sUJ!tX,o!tX1o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#;l+Q!#;g'K!#;g'K!#;g'K!#;g/Q!#;b$K!#;bA!ti+!s5+!#317x!u=1x!u=6!tC%y!sl+!#;XCLO1O2S9!/S,'!t9%!#;X-!$tN&9!tF&91!#;XHK!#;X+9!t%'!}s%L!#:p'!&u['!~`%!s?2!#;X-9!#3/,!sf3!#;X-M!#;X'M!#;X;Q8}O1Q!#;N$K!#;N790!#;N/!t\%!#;No!xp+!#:@$!&w,'!s5+!#:O<!sR+!s5+!#:O<!sR,i!s~;!#:O'!sR,b!tR>!#:@$!t~,!s5'!#:O<!sR,!s5'!#:O<!sR,b!sR6!#:O0L!#:O9!yk+!sM-!#:O<!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!#:O<!sR,j!sR5!#:O-L!#:OPL!#:OS!tX,o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#:O6L!#:O'L!#:O'L!#:O6L!#:OA!ti+!s5+!#:O<!u=,x!u=6!#:O,L!#:OGMO1O2S9!#y>'!t9%!#:O-N!#:O&!%4$%94!#:OHL!#:O,5!t%&!#9K,c!tL+Q!#:O'!s?2!#:O/5!#3/+!sf3!#:O-N!#:O'N!#:OGL!#:O83!#:O/!t\%!#:Oi!xk,!#:;$!0A/'!s5+!xk&!$wY'!sQ+N!sQ1N!#:u>!%'x'!s5+!#:u<!sR,!s5'!#:u<!sR,b!sR;2!#:u&!sR+!s5+!#:u<!sR,!s5'!#:u<!sR,b!sR6!#:u0O!#:u9!'2}+!sM,!#:u<!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!#:u<!sR,j!sR5!#:u-O!#:uPO!#:uS!tX,o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#:u6O!#:u'O!#:u'O!#:u6O!#:uA!ti+!s5+!#:u<!u=,x!u=6!#:u,O!#:uGPO1O2S96!sh'!t9%!#:u-Q!#:u&7!tF%97!#:uHO!#:u,8!t%&!}s%P!#:5'!'<I'!~`%!s?2!#:u/8!#3/+!sf3!#:u-Q!#:u'Q!#:uGO!#:u86!#:u/!t\%!#:uif!#~p$!/84$!/2q+11!#zv$!/8%0!#{j$:!sL=Q8_g04K6!#cR-MO2g04KVS99!v:'!sC/3S9:Q3BQ9!%w+$!sK2J!sK+;!sK$;O!-&>R6!'Pf%6!'Pf$S9<!$5S-!'Pi%6Np+06Mp+06LO3S9=!sW&!$5S,OO1Q9=!%ZeO!#eM,!u9$>g04L6!tg+!t=%!sI$!t=$!v3$p+06!$%6$p+06!{Y$Df0O;!ul+g04MRS9?Q4B!#s8$NiS9@Q3!--R%!s|/!$9x'!v13L!v1&K!v1&A!sC'!1{h&!$1c5!,jM+!1|d5O2S9B!sx,!~E$g04PAS9!~6%f0f2!#=c'3\Q5LQ3If0!sb'DQ!,wR,6!'FR'!s0$!sN&!#4u'0Q1wf0!$/H$O!s=,1Q3F!s='N!#5K-3H!t9+S9E!$CP%M!#5o03U!sJ-F!'/f$!sJ4S!sJ-!0P8%!sJ4f!sJ-H!'=;$!sJ'!sG%g!sG-I!0;Z$!sG%!}S7!x',9<!wi+!,rd$?g04QYS9JO2S9!yV%!wA,Q1Fg04RhS9Lf0!zt$g04T=S9!y3$OQ9=f!$Dr&8Si2M1ai2N2w1i2O2rci2P1wn1!#=9'2112M12N1112N2012O12Pi2Q2R!#3B$QO!$D6,!zW'Q!zR%9=!zA:!%Q^%6!%Q^$S9N!zA-!ya%L!uF-!y\%Q!y\,!yH2Q!yH+Q!yHBP!yH9!y_-GQ!y<+!'Zq1!y0+!s>3!x|'!s>3!xp'N!xp-!xd+N!xdF!}O,1Q!xT%K!xT0Q!xO$!~W%!uu$!#4v$O3S9OO3Q!x^%PQ9O!x^-!xHC!xB%!#6dR!,K5%6!,K5$S9P!#6d-!,K8%6Q!t]$!w6&S9Q!sW&!#6d,RO1Q9!-i`K!z,4!t5%P!v,,O3S9R!zA:!'YI%6!'YI&!z>2N!z>4S!z><!'O1'!s0$!z>?R!z>9Q!z>8P!z>:P!z>:P!z>:P!z>7P!z>FP!z>4M!z>69Q!z&+RQ9Q!z&N!#3+&QO2!x9%O1Q4N!s1'f0!#B,$!s@'!xR/Rp!yf+O3O2f0O3!sN%!sW;T!wd$!wI&!sW/p-0f1!y78T!y7&S!{:&S!v++7!y:&S!y:4Xf0!27,&!y:2!'Kk'!s0$!y:?W!y:9V!y:8U!y::U!y::U!y::U!y:7U!y:E!vN-!'ZR%6!'ZR$S9T!vN+6!yT&!s@%O3S9U!yW/!wh%V!t@$p+06TO3S9V!yk+WQ9Vf6O3S9W!ynK!#4lQ!,;4%6!,;4$S9XQ1gO3S9Y!#4o%!,;:%6Yp+06X!tb$O3S9Z!sZ&!#4o,ZO1Q9!&}}Gi2R2H!'1{$Ri2S2HN!s2$Sf1!'4p%9L!{2;!tP%!u/$O3O2S9[g04UMS9\Q4B!tF$!-G#$!}}'X!wO+9!zw&U!zw4Zf1!2>8&!#C%-!#Ce%!{00!'Ok'!s0$!sK&!{011!zq%Y!{02!s=&X!z@/!#B~$!t6$!{9&W!za1!#B{$!sG&U!sG7S!sG-S!sG7f!sG-f!sG-!sD%g!sD-g!sD+!{]9!ynQ!,4c%6!,4c$S9]!yn&^!yn&!,4i%6]p+06\p+06[O3S9_!sZ&!yn-^O1Q9!&u3GS9`!yk%S9a!yh%!s+$Pf0Q9L!yk3[Q!yJ$Q4J!yK&!sZ'f0!x8$1Q1!#7%59_O2!s_+Q1L!tc&3!z51!u~-!'Ws%6Z!#<Y0>!zL&Z!zL4_Q1Lf!uc$O3S9b!2By$!zX0Q9bO1S9c!z\4!-d0'!s0$9c!zX1!s]$!vo%!zY0!s>+]!zZ29c!zV+\!zV4!sC%U!sC7S!sC&S!sC7f!sC&f!sC-!zJ'!s@%g!s@+O!#6}J!-iF%6!-iF$S9d!w-+?!w-&[!w-4`Q1Lf4f3f2O3S9ef?!w-6eO1S9f!w-4!-f['!s0$9f!w-3e!vn%_!w-3e!wF4!w-%!%?{'6]!w-5f!w-+]!w-5f!w-+]!w-5f!w-+]!w-2f!w-+]!w-9!~LS!-g{%6!-g{,S9g!~I&!-g~%6cp+06bp+06aO3S9h!sW&!~I-dO1Q9h!#G&J!tS3!%Wb%6!%Wb$S9i!xt+A!xt&]!xt4cQ1R!2JC$!xi11RO1S9j!xi4c!xi+cO1Q9j!xi21R!xQ%b!xi2!s>'a!xi3!%;h'6`!xi5j!xi+`!xi5j!xi+`!xi5j!xi+`!xi2j!xi+`!xi;!v:'dQ1SfC!v:6SO1S9k!v:4d!v:+!x6$k!v:3S!uz%c!v:3S!vR4!v:%k!v:+a!v:5k!v:+a!v:5k!v:+a!v:5k!v:+a!v:2k!v:+a!v:7!{{S!-l]%6!-l]$S9l!#P#-!-l`%6!t=$!t\$eO3S9m!sW&!{{-hO1Q9!+dqJ!x$%fQ1Lf:f9f8O3!2Ny$!x02mO1S9n!x04g!x0+gO1Q9n!x03m!wp%f!x03!s>&e!x03!%;&'6d!x05n!x0+d!x05n!x0+d!x05n!x0+d!x02n!x0+d!x09!u~2nO1S9o!u~4!'Na'!wC%o!u~3n!uf%g!u~3n!v>4!u~%o!u~+e!u~5o!u~+e!u~5o!u~+e!u~5o!u~+e!u~2o!u~+e!u~5!{-S!-q5%6!-q536!-q5%6kp+06jp+06iO3S9p!sT&!{'-lO1Q9!+ffJ!wi0Lf>f=f<O3!#H]5k!wn+!}q$IQ1pO1S9q!wv3p!w^%j!wv3!s>&i!wv3q!wv+h!wv5q!wv+h!wv5q!wv+h!wv5q!wv+h!wv2q!wv+h!wv7!ui-l!ui+l!ui&qO1S9r!ui3q!uQ%k!ui3q!v%4!ui%r!ui+i!ui5r!ui+i!ui5r!ui+i!ui5r!ui+i!ui2r!ui+i!ui3!z_S!-u]%6!-u]37!#Sg&op+06np+06mO3S9s!sT&!z_,70O1Q9!&bDJ!wT+n!wT+n!wT&LfBfAf@!zm$!wY2s!wA%n!wY3!s>&m!wY23I!sA$S9t!wa+l!wa5t!wa+l!wa5t!wa+l!wa5t!wa+l!wa2t!wa+l!wa5!uH/t!u0%o!uH3t!u`4!uH+tO1S9u!uH+m!uH5u!uH+m!uH5u!uH+m!uH5u!uH+m!uH2u!uH+m!uH1!z%R7!-yi%6!-yi37!-yi%73p+072p+071O3S9v!sT&!z%-4O1Q9!+R-N!w3%LfFfEfD!${%%71!w;3LfGfFfEO3S9w!sI4!wF'9wO1S9x!wF'70!wF5x!wF'!sC4S!sC&S!sC7f!sC&f!sC-!wF+x!wF'!s@%!yf5!u9$26!u-%2!u-526O1S9y!u-+1!u-5y!u-+1!u-5y!u-+1!u-5y!u-+1!u-2y!u-+1!u-/!yLS4!yL%73!yL48!yL&7p+076p+075O3S9z!sT&!yL-8O1Q9!+5@N!y+'JfIfH!yL'4!vy68O1S9{!vy+4!vy5{!vy+4!vy5{!vy+4!vy5{!vy+4!vy2{!vy+4!vy1!tl29O1S9|!tl+5!tl5|!tl+5!tl5|!tl+5!tl5|!tl+5!tl2|!tl+5!tl,!xeS8!xe&7!xe4<!xe&;p+07:p+079O3S9}!sT&!xe-<O1Q9!1BEQ!#6h$LfNfMfL!#Ao$!v\&7!v\4!sP%OfNf!$2A%~!vl+8!vl5~!vl+8!vl5~!vl+8!vl2~!vl+8!vl/!tU4PfOfN!tU$:0!tU+9!tU4!sC%S!sC7f!sC&f!sC-!tU'!s@%g!s@+!xAW<!xA&;!#O:$:1!xD/@!xD&?p+07>p+07=O3S:2!sW&!xD-@O1Q:2!xDQ!vC'RfQfP!xD'!v@$;!v@4!sP%SfRfQ!vm%3!vP+<!vP53!vP+<!vP23!vP+<!vP,!t64TfSfR!t6%4!t6+=!t654!t6+=!t624!t6+!s@$!w^U@!w^&?!|y4D!w[&Cp+07Bp+07AO3S:5!sT&!w[-DO1Q:5!w[Q!uy'VfUfT!w['!uv$?!uv4!sP%WfVfU!vK%6!v-+@!v-26!v-+!2Cu%!so6XfWfV!so%7!so+A!so27!so+!s@&!vuQD!vu&C!vu4H!vu&Gp+07Fp+07EO3S:8!sT&!vu-HO1Q:8!vuQ!uZ'ZfYfX!vu'!uW$C!uW1!sM%[fZfY!sM'g!x:&!%:_%0!tt$Q1!t&$!#sY57H!u=,!w0$!#lL-0f\f[!#lL%9!yX$!s=$1f]f\O3fi!vpU!-aC%7!-aC37!-aC%7Mp+07!s0$KO3S:9!sT&!vp-NO1Q:!&UaGi2T2HJpB112T!#oD$i2U2s!$4+$U!v05:8!uw1!v9$f[fZ!uz0!&qx%7H!v<%fh!w1&1!s;$Q11!w1;J!sd$!sL$O3S::!t;5Jf0f]!t;0L!s@&Kf1f^O3fk!w:U!$=K%7K!w:4P!t'&O!vu$p+07MO3S:;!sT&!w:-PO1Q:!&PGG!w41V2c!w4%V!v3;!v-%p+07G!z>3!sE,f\!v30K!vo0f]O3fjO3fM!#QP'7L!#QP&7LO!vW$Q!$J3'5Pf_!#YA&!s8&D!s8,!|i%2>!sM&!sB-!v>&1!sr/3H!sr33U!sr6!sM%!sB-O!sr0!~T'!sK$!t62!#`A%!s`$Q3S!sg&2=!s2&!sq-!#`o+2j!sD'!t@+!tw/!un,Lf!+H++!s2$!+DK5!sI-!s2$!+38'!s?%!s$9!zaS!$=k%7!&hK37!&hK%7Pp!zf+O3S:<!sT&!za-QO1Q:<!#_JL!xy%a!xy4b!xy7b!xy%b!xy-P!xy4b!xy4b!xy7b!w_%b!xy-P!xy4b!xy+P!xy4!sg$S!sg&!xy%b!xy+P!xy6!t@0!tw/!xy/b!xy-!+JF8!sI-!s2$!xy,b!xy?!vz-c!vz7c!vz%c!vz-Q!vz4c!vz4c!vz7!#},$!sB'O!sr0!vz+c!vz+Q!vz4!#}Q$!sg&!vz%!#uK'!sU$!vz3!t@0!tw/!vz/!+Mt+!s2$!vz7!sI,!s2$!vz,c!vz;!|sS!&kM%7!&kM37!&kM%7Tp+07Sp+07RO3S:=!sT&!|s-UO1Q:=!|sQDfe!xe7f!xe%f!xe-T!xe4f!xe4f!xe7!#~d$!sB'O!sr0!xe+f!xe+T!xe4!$#0$f!0{&+!s2$!sq-!xe3!t@0!tw/!xe/f!xe-f!xe9!sI,!s2$!xe,f!xe=!vf1g!vf%!+?F,7U!vf4g!vf4g!vf7g!uL%!+?0,7!+nx3!sK$!t62!vf+!sg$S!3+>&=!s2&!sq-!vf3!t@0!tw/!vf/g!vf-g!vf9!sI,!s2$!vf,g!vf9!|KS!&oY%7!&oY37!&oY%7Xp+07Wp+07VO3S:>!sT&!|K-YO1Q:!0RTN!xQ'i!xQ%!+<y,7W!xQ4j!xQ4j!xQ7!$&4$f!+;F,7X!xQ4j!xQ+X!xQ4!$&X$!sg&!xQ%j!xQ+X!xQ6!t@0!tw/!xQ/j!xQ-j!xQ9!sI,!s2$!xQ,j!xQ;!v<-k!v<4k!v<7!$&6$f!+7t,7Y!v<4k!v<+!+pK3!sg%S!32a&=!s2&!sq-!v<3!t@0!tw/!v</k!v<-k!v<9!sI,!s2$!v<,k!v<7!{eS!&t'%7!&t'37!&t'%7\p+07[p+07ZO3S:?!sT&!{e-]O1Q:?!#92O3Hfm!x#4n!x#7!$&,$f!+4J,7!$<&3!sK$!x#%\!x#4!$&Q$!sg&!x#%!#u5'7\!x#6!t@0!tP%!x#5n!x#-n!x#9!sI,!s2$!x#,n!x#9!v$-o!v$7!$&/$f!+15,7!$:|3!sK$!v$%]!v$4!$&S$!sg&!v$%o!v$+!+qt5!t@1!tP%!v$5o!v$-o!v$9!sI,!s2$!v$,o!v$5!{#S]!{#&\!{#4a!{#&`p+07_p+07^O3S:@!sT&!{#-aO1Q:@!{#QUfq!wk7!$#9$fr!wk-!$9~3!38O$N!sB1!wk'!$#]$!sg&!wk%r!wk+`!wk6!t@0!tP%!wk5r!wk-r!wk9!sI,!s2$!wk,r!wk7!ul1s!tR%s!ul-!$9X3!393$N!sB1!ul'!sg$S!sg&!ul%s!ul+a!ul6!t@0!tP%!ul5s!ul-s!ul9!sI,!s2$!ul,s!ul3!zWSa!zW&`!zW4e!zW&!sE$cp+07bO3S:A!sT&!zW-eO1Q:A!#??R3Hf!$#S$fu!wW-c!wW4v!wW+d!wW4v!wW%v!wW-v!wW+d!wW6!sW$U!sW&3H!s/&!wW2v!wW-v!wW9!sI,!s2$!wW,v!wW5!uB-w!uB+e!uB4w!uB%w!uB-w!uB+e!uB6!sW$U!sW&3H!s/&!uB2w!uB-w!uB9!sI,!s2$!uB,w!uB1!yqSe!yq&d!yq4i!yq&!s3$gp+07fO3S:B!sT&!yq-iO1Q:B!#i5Qfy!w,+g!w,4z!w,%z!w,-z!w,+h!w,6!sW$U!sW&3H!s/&!w,2z!w,-z!w,9!sI,!s2$!w,,z!w,3!t|-!#}u$f{!t|-{!t|+i!t|6!#~k$!sW&3H!s/&!t|2{!t|-{!t|9!sI,!s2$!t|,{!t|/!y%S!+b/%7!+b/37!+b/%7!xd$kp+07jO3S:C!sT&!y%-mO1Q:!&tIK!vg'}!vg%}!vg-}!vg+k!vg6!#|x$f~!vg'~!vg7~!vg-~!vg9!sI,!s2$!vg,~!vg1!tI,p!39$32!$##$1!,lS91!,lS01!,lS;1!,lS01!,lS11!,lS,!xHS!+Wo%7!+Wo38!+Wo%80p+07op+07nO3S:D!sT&!xH,81O1Q:D!#@oM!vL'B!vL+B!vL-B!vL:!,iY01!,iY;1!,iY01!,iY11!,iY,!t46!,fI01!,fI;1!,fI01!,fI1!36V-!wXP8!+Ma%8!+Ma38!+Ma%84p+083p+082O3S:E!sT&!wX-5O1Q:E!|zP!uw+F!uw1F!uw<!,c901G!uw2!,c9'Q!,1m,!2n'$bQ71Q!,-m/!s>&!sv%!sl/!%st%!,+>'Q78Q79Q7:Q7<Q!,-t,!2e\%!,-i0!2_>+2!,,d/1!%O^/!t#&!,,6-!sL%!%QI%!,,=-!,-^:!2^h$S:F!s{-12@Q7JQ7Nf0Q:F!sN,!vN&N!+{g2!+{=$!+{3$i2W!+{C$!+~d$Wi2X!s6%!+~n$X!+{S7!2r7+!s5+!%I1&47!#vD&g04VdS:G!y@&6O!~F'5!yq'1IO3S:H!${i,!{$R!&YC%8!&YC38!&YC%89p+088p+087O!{/$5f!#xrG012Mg04X@S:I!t8$!u/0!{z%!u9%p+081p+07ifkfcfgQ4Ng04YRS:J!'cq$84!vK$4NQ:J!'[0$!s8,1G!+;'$!s81Q!s84R!s84S!s84V!s84W!s833h!sJ4X!s84Y!s8+OFQ1Up!w-$:H!u^$O3g04Z`S:Kp+087!w'&!v;-O3S:L!s=31JO3S:Mp+082p+07ff_!#Bi&gQ3IQ:M!$+I%!s3$LO1O1O3eO6!3T:$87Q!sb&!tL$\2S:Np!xD+!tN1!s5+1Kp!#K[%!2?_%!ux'!sx%!v2/Z!s84b!s8+p+06[!s=%g04]CS:O!&#F$87O1!s0,O2O2fa!1kM&gp!#5o%!zt%2=Q3e!1Qj$Bf0!%JP%S:!%3U$3p+06O!sZ%1KO1f`O6p+06K!tZ'i!tZ0COD!3W'$8!$E0%!uh/O3O2g04^Q!|-+!{d-p+0!sW$1!xM%p+08!{o&f]fzp+04np+082f~O@!}=R1\!$kF$8!$A?38!$A?%8;p+08:p+01OO3S:!{G$7Q!~z+<O1Q:QO2!}PE!tiS]!ti&!+F;38!+F;%8<!tn'1PO3S:!|x$8!ti,=O1Q:R!tiE!#4iR!&`Z%8!&`Z38!&`Z%8=!tl,!#4i$9!td,>!#6K'!sL+1QO3!v`G!%8m$!v\I_!v\&:!ts4?!tM&>!tR'1RO3S:S!sT%!tv+?O1Q:S!te?!tXJ`!tX&!$Bw$!s@'f3Q!4ED'!ti+!$C,%8?!tn'1SO3S:T!se%!ti+@O1Q:TO2f3!ti9!x?S!&`P%8!&`P38!&`P%8A!tE$!v5%!x?$=!t\,B!x?+!sL+1UO3S:UO2S:V!xEI!vbBb!vb&=!vb15!vb6BQ:U!tp&Vf5!tJ3!t5Ac!t5&>!t516Q1ff2!t51!-BI%8B!uo'1VO3S:W!se%!v;+CO1Q:WO2f6f2!tX/!wiS!&`y%8!&`y38!&`y%8Ep+08D!tB%!wi$A!tT,F!wi+!sL+1YO3S:XO2S:Y!wiI!vQ9e!vQ&@!vQ18Q1ff4!vQ1!+;K%!ts&p!2bz%:Z!se%!t{+EO1Q:ZO2f8f4!td%!tG8f!tG&A!tG19!4O5%1O2f5!tN1FQ:X!v7&Yf9f5f1O7!wNS!05d%8!05d$S:[!wQ/!$;_%8Ip+08Hp+08GO3S:\!sW%!uW+J!wT+!sO+1]O3O2S:]!wQI!v&3h!v&&C!v&1;!v&&3O2f7!v&1!$A_%!tt&p!2_7%:^p+08D!ty,IO1Q:^O2f<f8f4O7g04`1S:_!vRP!+'X%8!+'X38!+'X%8!s'$K!v:%!zz$H!tQ,M!vL+!sL+1`!#8~Ff=Q:_!tnGH!tn&G!v\1?!#3c5!#DN&!tz%!v@%!u#$G!u#,L!u#+!sL+1_!u#$?!u#9f9!tw$!tn<!-9`%8F!tn1>Q1ff:!tn1!$B\%!ti&!uS$!tn%F!tn,K!tn+!sL+1^!tn$>f:!tn/f5g04`KS:`!tb&:[!tK+=!yq&5O2f!#>F$S:a!{o-!{[+]f=f9f5!yQ%fS:b!so1p+01j!z|&!0?H%:a!~y$f1O6g04am!uF2p!zo&!|F&!t51g04cEQ1G!#Xt%!'iZ'8GO1p+01@O4f0O=O4!s$%i2Y5HPOST!ug$Yi2Z4Hms!uu%Z!ws$2n21!&`^$10!1ui1!vC&1!%df/!sL$!%FD$!sL-1!sLH2!sL?212Ii2[3HX!,O1$[i2\4HRC!s4%\i2]3HM!s3%!'c:/!#Qs683O3O3g04ca!sK,p!#P44!#RL,p+01Zf[p-0Q!1w%mg04eCS:c!sB7f3O6S:d!,U^G!,Y}':eO7S:f!,WpC!2?KE!1~/':g!,WTB:gQ:eO7!,Vz'Mf0f2Q4QQ4RO!#WB$!,W-7^4__p!$NA$^!vw&1Tf1!#N&%b!#N&$hQ2=Q3\f1!#\J'3\f2!#NP$2!sL$S:iO!#ZD/pB!,VN'^!$>%+Lp!3It'!s2+f3f|!tp&7f1O;O6i2_7Rhold6!s=%_i2`5!s7$!tv$`i2a5Rbits!s5$a!zp+!|2:i2b5Routp!s5$b!sUEc4!sU$B012c!{u7!sT1d3Rin!s3$d!sSEe3Rpl!s3$e!sSEf4Rlf!s4%f!sTEg4Rpt!s4%g!sTEh3Rnh!s3$h!sSEi4Rhv!s4%i!sTEj4Rnx!s4%j!sT?2!#3z&!#5P$Sf]fC!sV$8!s<0\fEfYfQO8!#A]Q7!#:Q%7!-M337KQ::!s@&!#o^,KO1Q:!+,HGei2k4Ere!y:%ki2l3E!xr&l!yuEm4E!yu'm!sTEn5Elef!sU%n!sUEo4Ep!t'&o!wqEp2Ec!s2$p!sREq2E!}#%q!sREr3RI!#3[$r!sSEs3Hb!,d&$s!sSC!s+$T!syEt4Hm!$`U%t!sT'1!sT9R!s+$Si2u2r!sX%u!s+$V!s+$U!x{&3i2v3w_si2w3w_ci2x3w_rn0112G01013112v12w12x!s^$Pi2y1u!sF$y01010!t%%M!t[%!%Yx=Up!%b1'!#\~%egS:jQ4Bf0O2S:!%3x%!%]}-1Q!%]i$W!#p7'!{p$!%b40Kp!%b41!sb%!'PM&!%[:$!tO$O3S:l!%^a'XQ:lf7!$n2U6!1?q%6!1?q36!ub'[p+06Zp!%Zm$S:m!sT&!}I,6\O1Q:!4&]K!um%!%]&/!um$U!um4!#qW%!tK&!t|$O3S:n!um+[Q:n!4tE&!s['6!tY$!sG&\Q:m!4ru$!v4F9d!uu/!1=[%6_p+06^p!%Uq$S:o!tF%!uu/`O1Q:!4teK!ts$8Q9_!$h>$9!#JF%!t1&!vm%3S:p!z<8:oO2Q!yt$!uV%!$;<%6`!tx,O3S:qf@O3S:r!x{S!$4t%6!$4t$S:s!v/$S:t!v2&!$4z%6!sK$!%R$$O3S:u!sZ&!v2-eO1Q:u!$h8I!~C$!%]@$012N!um6pO2Q!|m$!s1$!uu+`Q:of?!vg&!sX&!sM&qO2S:v!#q%I!uW-!uC&!#pNLQ!#RA@!%UW,!%UC&!tp%9h!#QNE@!#QNH6!-2Q%6^!#O^0B!#QN46!-2b%!%W&%!uc$O3S:w!se%!v\&wO2fB!tj9p!|e%!#Q<3!%Vh/1fp!%Vh/!tH$!+/c%!tC&!u,$O3S:!u7$]!tH'xO2fA!s8$!#^B/9JQ!#Pj'!un-!$D>%6!$D>$S:y!tR+@!#3\%\!tR1aQ:q!u8&vf@!s0%9JO7S:zf6!t1$FQ1GQ9JQ9JO3!&-E$g>!s`'g04hMQ:q!s`&O6S:{g04idS:|!sJ%!%-5$:qO1O1S:}Q:}!sP$!sU%5S:~!#q6'9JO2Q:`Q:{Q:~!tH$U!to0!#5_%X!s;'O2S;0!t_%k0S;1Q1w!t6$S;2Q;2O2S;3Q:rO2S;4!#pT$TQ:`Q;0Q;4p+06L!s4$3Q:rg04lAQ;2O1f0!#R:$g04mZS;5!t9&!u%%O3O4O4Q:ze!#Ra&!~?0aO1Q:qO3g04nn!s:,p!#4;0Q:qfDf1O7O6i2z3HL!#<O$!2}a$Sf9f0f8O!2EL$9!#AlB!s+$!#>f+0!#>f>!s+$Nf0!#tM$!#6H7lO2g050R!%pA-8SQ8SQ9`f0n!t,'!s}6!s+$O!tW&10112M01!%t8'P1112P21!%t8$!2|Q$pB2!sd$212M!sv-Q!#AY6!#Tt0{5Hlas!#DX${!uF$3BQ9>O1!#5I-!$vk,g051iS;6!xa$g053CS;7!x~%Kg054YS;8g0564S;9p+06Jg057OS;:!'LC%JO1g057oS;;!#Ob$6JO!2`p$S;<O2!vR$8MS;=Q2j!sG-!sB$1O2!$x+$!$$uM9N!#<b-QQ9R!u0$!$$MN59^!&fo+f3O!&Ay%g05;8S;>Q5UQ2K!&g9,!&E7%!&gY+!'=z&!&T8+1!'@h+Q2Kf0Q2cO!4t^%!'@p%g05<@!sX,f1!$/o52YO2S;?!$/k+2Y!$/d+ZO!#T7/S;@!-5h0Y!$/Q2S;A!$/T0!sh/!sF$BQ1!2Qi~!2Qi,g05=QS;CQ1GQ!-3R+3Q2GO1O3S;DO2!2Q~1!#Z8D;!-2|6!-2eU!td&FO2Q70!tQ-7H!-57$!2SFB:PQ1TQ2BQ3dQ2cO1f!$1z$f!$1r$S;E!w=0;f0!xt&RO1f9O!2SN'212C!s+$D!s+$!$3N%O3Q!zP2M!zP+S;Ff0O6!z8/Q;F!z9/g05>4S;Gg05>US;Hg05?]S;I!'Bq%Jg05@cS;J!~L'AgS;K!w$$^!sv$!+D>%!&JE$vO2!s>'T!s;+!s6%N!s61!#8'$!s6,!'dD$L!sV,[!sF1!%R3$!sF,!%Q~$!s6,!#3p$!s6-L!sV2S!t-2W!tN2P!sF2K!&^X,5VO2S;LQ4:!y7$!%,G$!s$9g05BDS;M!s0$CKS;!un$M!sp%2g05DXS;OO4S;PO3S;Qg05E\g05FdS;R!4b}/!s%b3RO1S;SO1S;TO1S;UO1S;VO1S;WO1S;XO1S;YO1S;ZO1S;[O1S;\O1S;]O1S;^O1S;_O1S;`O1S;aO1S;bO1S;cO1S;dO1S;eO1S;fO1S;gO1S;hO1S;iO1S;jO1S;kO1S;lQ8\Q3>Q!uOJ!s[%mO1S;nO1S;oO1S;pO1S;qO1S;rO1S;sO1S;tO1S;uO1S;vO1S;wO1S;xO1S;yO4S;zQ4^Q!{-$Glg05I4S;{g05ITg05JFS;|Q2bg05KNQ5UQ;y!|4%}g05LVS;~Q2MO1O4S<0Q4:Q;HO1O3S<1g05M^!{y'Q!'Kl'OO1Q!'Kd%!yE-;Lf6!#Bo%!y]02CQ2Dg05NhS<2Q2Sg05OES<3!4hX$<4O!$K9&8Q1ZQ4<Q1CO1S<5Q<!'LY$FQ1BQ<5!}j$Oe!t\&K!']5$g05PeS<6Q!}`%LQ!}[8P!}[7P!}[2P!}[2P!}[2M!}[2P!}[2M!}[2M!}[2M!}[2M!}[2M!}[2P!}[2M!}[5!&[&&!}XGQ;MO3Q!}N%!#4C%2Q!}I$<7Q;lO2!x@$O1Q3>O4g05QiQ<5f0!25#'Gg05RKf0O1Q<6Q<7!yZ%3O2i2|2b!#^f$|O2eQ!#6B+Q;PQ;zO4eQ;GQ;HQ;QQ!yv,f!'Sd,<6!sQ$}O2!s1'!zO&2O3O1!sy3<0O4eg05SH!s{%O2O6O6g05SiS<8!sP/!{x$Q;zQ<1O3O4S<9eQ<9g05U0!s?$!s}'KQ<7O3!sU&<0!s^,!{r+O3S<:f0O4Q!t0+KQ<7Q<:O4S<;eQ<;!#L`&!'dt&MQ4sO2S<<!zh$!zI'!0jc'<!%L>/!s[-wO2S<>!s[$T!sX&!}D%?!sS6yO2S<@!sS$N!sS+S<AO3S<B!sV6|O2S<CQ!sG%D!sG6~O2S<EQ!+-y'!tL+F!sS550O2S<GQ55O3S<H!sG6CO2S<IQ!'xM'N!st'J!sS6FO2S<!~6&!|r&Q!#y@&!&qo$!sb%L!sb6HO2S<M!'mg+!t7+N!sS6KO2S<O!'iz+!sS+P!sS6OO2S<Q!'j'/QO!'j'&!td-RQ2gO2S<SO2S<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2f`Q:`Q<?Q<[f\!s1$BQ<ZfX!s1$DQ<YfT!s1$FQ<XfP!s1$HQ<WfL!s1$JQ<VfH!s1$LQ<UfD!s1$NQ<Tf@!s1$PQ<Sf<!s1$RQ2gf;Q2!#Q[%!s$3!um,!zl%!#6N'M!#6N/<=Q!#6?-Q!#6?1Q!#6?1Q!#6?1N!#6?1Q!#6?1N!#6?1N!#6?1N!#6?1N!#6?1N!#6?1Q!#6?1N!#6?4P!#6?YO!sc%!#6?&\Q;RQ;jO1S<]!'z42!~%%<6Q<\Q;l!sD4@!sD-RQ;mO1S<^O2O1S<_!sO0CQ!s72E!s`1nO1S<`!t-4G!sL-~Q54O1S<a!sL4I!sr1oO1S<b!sL4K!sL+g05V>S<c!sT$pO1!s-$qO1O2S<d!s^4M!t+1sO1S<e!sL4O!sL1tO1S<f!sL4Q!sL,!tM&v!tM&w!tM%g!sY&2g!#?>'!s$0S<heQ<heg05WFQ<\!{M%4^Q5|!#;'$XNS<iO2S<jQ!1UU$<iQ2DQ<]O4Q4^Q!s=0SQ;l!s=54xQ<^!s=6{!s=9}Q<`!s=5!-eg&<a!tF6_Q<b!s=55EQ<d!s=6GQ<e!s=6JQ<f!s=6NQ<gO4Q4:Q<j!{x;S<kO3S<leQ<lQ:`Q!$ZK'!#;-'!0x>'<mO2S<nQ2BQ<m!&iC6!s%~!s%]4!56U1!s$CS<!|B$p!sPE!s$?S<qO1S<rO2S<s!$fA1!#6r$R!{K%tQ2B!s8,Q!sX%uO2S<v!s[1N!s[-w!s[$N!s[1xO2S<y!s[0!#7d$!s[&zQ2B!s8,!#]T$<{O2S<|!s[0!#81$O!s[%}Q2B!s8,Q1_Q!v=%~O2S=0O2S=1!tu1[!t@,=!#Zu$[!tu0=3O2S=4!s[0!#9'$!t@%=5Q2B!s8,Q!t8%6O2S=7!s[1U!s[-8!s[$U!s[19O2S=:!uR1I!s[-;!$bc'!uR'15Q<!#hs$=<O2S==O2S=>!sh1L!sh-?!$gA'!sh$2bO2S=@O2S=A!tz1S!s[-B!tz$S!tz1CO2S=D!vi1W!vi-E!vi$W!vi1FO2S=G!tm1P!t8-H!tm$P!t81IO2S=J!t81!#<3&Q!#V%&=KO2S=LQ2BQ=K!xd$pO1S=MO2S=NO2S=O!#AZ$=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=!sq$WO2S=XO2S=YO2S=ZO2S=[!#lT$<nQ<sg05YVS=\!'vf%RO!'6[$S=]!tm'!s>'O2!s8'!sF$^!u5,!sI%!5XR&!#a{1=_!#bY%!&~$$!vp&`!#b`+!s>%!,7j'!$jS'!s>%!%LP%!sy1a!#bv/!sO%U!$kP4S=b!$kS5!sU+!s~0!sU$cQ=\!#6v%U!v#+d!sd'!s>'O2Q!ut0!s>$W!ut:e!#eO&!xh$f!#eO,I!uf,J!s\3g!#eO0I!uP5h!uP1J!uA3i!$o`&!xy$j!$o\,U!tF+!z'%k!tI1l!$oL0U!tI5m!tI0!sk%n!tL1o!ul'mO2S=p!ul-m!ul,n!ul3q!ul1m!tI5r!ul1n!ul3sQ=\!#cT2!2Be&S=tO2S=u!#db$=v!sk&=uO2Q7;!x>,!se2!2?d&S=wO2S=x!$p=%!u01y!$sn-6Z!{J%z!$sq16[!{J4!s>%\!{J7{!$st46]!{J7|!$sw:6]!{J7}!wa'_O2S=~!wa-_!tk,`!t\2>!$uR02_!tU4>1!tU1`!tF2>2Q=\!vq&`!vq'>!3jh$M!s>,O2Q=n!wR,!s>%b!sV+4!tf35!#oJ/;?Q;@Q;AQ;B!~$$Tp+06f!~$'>!u`+!s>'!~$3!s>$h!~$9>7!sy$Np!&M[%2SO2S>8!sd'!s>'!#5|+!sF$9!t+-!sI$i!sa+:!t/3;!$J}q!#p=BZGS><Q1GQ!s+%!3rs+!#CX?!5oB-!#BR/>=O2!sk&4vO2S>>O3!s{0!+IR$S>?O2S>@O3S>A!#qH0:d!#pv-!-|FCg05ZjS>!#si$jQ>>O3S>CO!-~v+!#pe>!s+$!$K>+!wm$>Q2>Q>=!#ci$!tu%Df0!1k1%!x6&jf!#H^%>!#q'1!$K7'!#q`$!#8d$!x\$J!#xM&!#8|+iO!5mF,S>FO2S>G!sB,p+06IO!-z3$7i2}:!-zc$62!u:&}i2~!s:,!$~Z$~i30!s:,7pB2130i31!s:,8!s:$1i32!s:,9!s:$2i33!s:+30!s:$3i34!s:,1!s:$4i35!s:,2!s:$5i36!s:,!u&$36i37!s:,!wD$37i38!s:,!u>$38i39!s:,!u>$39i3:!s:,!u>%:i3;!s:,!u>%;i3<!s:,!u>%<i3=!s:+4!u>%=i3>!s:,!u>%>i3?!s:,!u>%?i3@!s:,!u>%@i3A!s:,!u>%Ai3B!s:,!u>%Bi3C!s:,!u>%CQ=]Q=_Q=`Q=aQ=bQ=cQ=dQ=eQ=fQ=gQ=hQ=iQ=jQ=lQ=mQ=oQ=pQ=qQ=rQ=sQ=vQ=yQ=zQ={Q=|Q=}Q=~Q>0Q>1Q>2Q>3Q!#5P=>6Q>7Q>8Q>;p-0!#3[r:d!//0X!$WQ$!#}/-!#p'$>H!~]+!$XW84O6S>I!#|r0!t8?>CQ70!#4#%<rO2S>J!~rPi3D4__p2pB013D!v`,1T!'&2$!$WF$JO2f!%4%$2BQ>E!t8$!~m5pB113Df0Q>FQ2=Q>D!~B,O2!~N3!$W0%!s+$}!s+$~!y`$!{-%!zx%!zj%!z\%!zN%!z@%!z2%!|<%!|-%!{x%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CO4Q:`Q<vQ=[!s/$tQ<u!{6~!{6O!#;h~!#;h/Q4G!$'4/S>KQ:dO7S>L!zG,m!yjIS>M!#9a,B!47w&>Nf1O2S>OQ4p!yS5S>P!#9E+!#y%&iO!5ot&!#9M0T!#9M5QO2S>R!sB,p+06G!#9M&p!y}~!y}K!#5y~!#5y~!#5yx!#Be%j!/Hw&VO2S>SO3S>TQ70Q!#6#'S>UQ!#5g$S>V!#AfIj!sh$!#5_&S>W!#AVI!#5Z;Q2>f0!tr&X!zK$S>Y!#5h$S>Z!$3c$!#6|$[!#5m>Q!#K8&T!#5m,!zn1!#5m~!#5mXyQ=Z!s/$wQ<x!{&~!{&LQ>MQ!#331!#K3+!6:h1>:!~|&\O2S>]!sP,p+06H!~|~!~|~!~|~!~|~!~|aRO2O3!~v0Q!#A\1!~Cl!yX'!#A#%!~0A\!~0'N!~0-!yz1!~0~!~0Z|Q=Y!s/$zQ<{!#@w~!#@w~!#@w?m!#Sd1!#@GK!#S&,48f1O2!#@:9_!$vj$!#oI$iO1!44P$!s5+p!+pS$p!#3d~!#3d~!#3dz!#3as!#>EA4HQ!4:3'!#YdKjQ70!47h,!#YQPf1!3wY%a!#ME%f!#uU$!#Y37!#Y\$!yL+!yX~!yXe!#3B$=1Q=!$30$}Q=0p+02=!#:W~!#:WP!s%8Q!$WV%!s%@!/b[8RO2!s71QO2S>`!s:1>O2S>aQ4cO3S>bO3S>c!/bt%S>d!t#&!s/K!/cL&!$%i,>e!|7+!/cT$!/cZ%!/j/$f<!s<0!sB3!/cq$;O2S>fO4f<!sA'O4S>g!sb+!sV'5!sV&7O2S>hO4S>iO4O4f1!t26!s`16!s`&:O2S>jO4f3!t8,!tD/!t}9!sa$9O2S>k!u&+<O2O4f4!u#/lf2!uW:8O2S>m!$9M&S>n!/fSw!/ml$i!xc$4O2S>o!#?p&!%3G_!/cz$F!sr4!tZK14Q33O1O2S>p!#4a'O8S>q!tfBg05[MS>r!#B{UpQ!45M-O6S>s!u{`>o!sw$!uF'!,-c$S>t!#O#'u!t,C!u=Xt!u=4v!u=D?!yPa6K!47K+>w!#a;:>O6S>xO7S>y!vva!#Gl$!4<U$GO2S>zQ4jO3!w4,2OO2S>{!{0m>z!srK!vhc7!vh+!ve;?O6S>|O7S>}!t\~!t\$1`!t\D@O6S>~O7S?0!t\Z!t#:AO6S?1!s[RBO6S?2!s[RCO6S?3!z2B{!$g21!/s4}70!{,']!|e,?4!u5;DO6S?5!t\~!t\&36!t\-6!t\;EO6!tYy!#y_%!v7%E!tY-!zY<F!tY1!#GDE!#n-$~!t'+!/vK$S?!s,$!s1%9!s1'!/veD!s+$A!s+$Bi3E4__x4pB013Ei3F4__x5!s4$Fi3G4__x!s\$3Gi3H4__x7!s4$Hi3I4__x8!s4$Ii3J4__x9!s4$Ji3K5__x10!s5$Ki3L!s5$1!s5$Li3M!s5$!#oj$!$x,$!#U}%i3N4__p3!s4$Ni3O4__p!ti%Oi3P4__p!ti%Pi3Q4__p!ti%Qi3R4__p!ti%Ri3S4__p!ti%Si3T4__p!ti%T!#F8b2=Q2Mf:O2S?:!$1O'f=O2S?;!$&O/?<!#^Q$f<!+<5$8S!s?'=!s?'f;O3S?>Q?=!$<^'f<O2S??f@O2S?!,8]&2>f<!%T{$O3Q?;Q1TQ?;!6{|&?;fF!s0$fHQ1TfIQ1TfJQ2Bf=!%rq%O!&%0&B!tx+A!6q~&?A!6oO,>Df=O2fP!#M]$=!z,$!uI/!s+AS?B!sSJ!#NP&!/|>%pB113E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mp!#[_,!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$TS?Cf0Q>GQ>]Q>R!w9$X!&<_$!#Ov$S?D!#ci&W!#Vh&!sE-!#hX$?E!#\s&W!s_-F!#dM,\!sb+P!sb1!4\F/!sC+!+BF%!xZ%\!s;/!$J<+!t?$!su0=!sg/!6re3!#RA,!#q|'!t%,!#q|&!y6'S?!{@$!$?c$!4_W&S?!$DS$Lp!$4V&bO2S?I!$9}5h!$w:+?J!$:a$?KQ?J!sE/!sm+!$EL$fO1!t>/!vQ,!#h&+!#s|+!s:,!$-_'!$K?$fO1f<fJfKfLp!45S&Pp+02Xp+051p!,M8&Fp!+=8&Hp+06IORp!#U@~!#U@V4Q=W!s/$2Q=3!#lf~!#lf][!wl+Op!{{2L!#4r'!sC/S?MQ!3XP&!x/%!&$5$?NO2!su,p+06E!#m3~!#m3~!#m3~!#:HX!#YT'>c!#Xg$?O!s:&!s/9!#XU0S?P!#XQ7!#VB46O2S?Qf:!#Vo,!s2:S?R!#W}E:Q>k!#Ws0S?Sf:!sL5hO4!t-$!sq5>mf:Q>j!#Wr1?Tf2!u&&5O2S?U!$j/%!#W]A!#SlD!#Qw[!#QB<<O6O7S?V!#MX~Q1GQ2FO2S?W!#M[A=O6S?X!#Pl~!#Pl$14Q!3t'%!#Gc&YQ>x!tF~!tF'<O2S?Z!tD+[Q>|!tD\>~!#J^X!#vz&?W!#vr2?1!#O4]?4Q?2!sd]6Q?3!sd]7Q!#O`/>W!#Kd-!#KlTpB013E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kp!#yl-B013N!s+$O!s+$P!s+$Q!s+$R!s+$Sp!#J5bFQ1Gf9!#I[2\Q?\!#IL+9O2S?]!#IS$^!s=,7O2f>!#HX%:f@!s0+!7J1$fD!#<h'f6f:!#{m&E!#IG0:O2S?_fG!sc&_!7A|%!#IG%:O2fK!#IG$:!$>D0!s+Y!#I2_!#H~T!#H{-?N!#F[&[!#?E,`Q?GQ!#F#$!#?K+5VO2Q?IQ?K!#EW7!#EM7!#@0+!#EM?!tK+fJ!#EI+4;!#ED0Ep!#ED1Mp!#ED~!#EDV7Q=V!s/$5Q=6p+025!#s^~!#s^~!#s^-!#qt9!s+/?U!#p01!#p<4!#qb5<!#?[%!#qU?>mf6Q!#qFG>lf2!s=,O4O4S?a!#?uC!#mxB!#@?Fu!#@ad!#jChj!0X},<!~&%b!#jH$!#<}'!t5`!#=|$?b!srJ!#i%D!#gm[!#gR<!#g7<!#ftB?Z!#ft>!#aM&S?cO8S?d!#<b~!#<b&3L!s+$!#`]/!s+$!#<n~!s%+?<Q?=Q!#_2$!#^v-5f<!#^v&!#]5~!#]5ke!#;8/MQ?LQ!#;%'!#:o$!#YK9!${#$!#:|b!$|J$!#YK6Dp+02H!#;,A!#YK~!#YKX:Q=U!s/$8Q=9p+021!#;,~!#;,~!#;,9!#9,~!#9,~!#9,Y?b!#|?'!#8u4!#5?~!#5?jQ!#hP0!~APH!~AhU!~A@L!~A~!~Ay>Q=T!s/$;Q=!$:{~!$:{KQ>^Q!$EG$!%2a&!'Po-!s6&O2O2!sD,p!4wZ$pB!$EV~!$EV~!$EV~!$EVm7H!#|fV=<!#|f,!$E4SB!%o4%S?f!$E7&=<!$E7?!y,+!y932!$E7~!$E7YAQ=S!s/$?Q=@!}5~!}5U?I!|},p+0!7tm$!|o~!|o~!|o~!|oW!&NC,:e!{yP:hQ7K!{a?!#5v+!x'~!x'c!{a&DQ=R!s/$BQ=!#s9~!#s9`Q!#D}C!$Md1!$MH2PO2!113-S?g!#sB&!s/J!$M=4!$M:?;!#YQ6hf;!#YQ$;!#YE,;!s`4?Q!#ZDC!sS'5!#st3!t&8!#[#1;Q>f!#sd0!#Zh-S?h!#s_G!#Ha~!#HaM!#tK<?XO7S?i!sgZ!#<H@!#[=$aO2S?j!%5y0!#rPG!#[;Ej!#[;~!#[;I4Q?1O7S?k!sg[6Q?2O7S?l!sg[7Q?3O7S?m!sg,mO8!s$9!#MC~!#M=K!#4lX?]Q7;Q??!#Ze-S?!7Im%f;!#qO2!7I]%!8A`%?pQ?o!#qG+;O2f?O2S?q!s:%f;f5O2fAO2Q??Q1TQ??!$;~'?!$;~%!#q>%<O2S?rfH!sD&r!81k'=Q>D!sD%sfL!so$!#\wI!#]C~!#]C,!#]=H!#Qk/!#q$$=!%Vh%f!$2-1!#]>]!#QqA!t='!#Qq3<!#]45!#Ql-NpB!$2y~!$2y~!$2y~!$2y5!#>oM!$2b-?P!#=m;!s+/?U!#<R1!#<^@!#=n+!#>9E!#qWE!sS'6!#>9B!#=]~!#=]t!#=>[>x!#RcC4H!#_O+!#_Q-c!#94~!#94WB!#_K+i3U5__p!$PN%U!{Uc?nQ?oQ!#8y$?qQ1TfAQ2=f5f9!$&i&??fC!s0+E!$'D$G!$Mj,2Bf<!$Me1?r!8B-&?r!8?;&?sfO!#Uz$<!$MTQ!#8w~!#8wP!s+$!#o6%!s+$U!#cv=2=!#8_-!#8,&!#9:C!#d,^!#9:?!#d$>Qp!#Q6~!#Q6VGQ=Q!s/$EQ=F!$Ih~!$IhV?E!s+$DQ!4{0&!wO%ZO2S?t!$|Z$!$R]&p+06F!$I5~!$I5~!$I5~!$I56!#4ZA!#Tz17=Q>b!#Tg'u!#=G&!s/8!#TU0!#=b1!$HO3?Sf:Q>i!$Gn,!$GL$!#<4&!$GG~!$GG-!$Fh[?YQ!$Ep]?[!$E6^>|!#SAW!$/a2|O2S?v!$C{2!#TCW!$%g$XO2S?wQ4HQ?v!#TC'~!$m&H!#RHD!#R%D!#Qb,!$Cx6!$Cv~!$CvK!}NY!$CW$!$CC$?]!$C<']!$C<%fB!#PX&>!#?>$!8V2/Xf9O2fC!$eb29O2S?x!#?V%Q?x!$CK&!#Q%$9O2f!%w+$f9!$CA`!$C;~!$C;/!#>h/tQ?F!#{]/!#>IK!$a8I!#9v'!$Bi-!$a&>Kp!#>@~!#>@VJQ=P!s/$HQ=Ip+02A!$-]~!$-]~!$-]9!%2:D!$@d~!$@d~!$@d:>z!$-]$!%'k4!$wHZpB!$-]~!$-]2!$9x0DQ?E!}~3!$lE:D!~3g!$m3'!$lE8T!$lE~!$lEwOQ2g!s/$LQ=NQ5pQ!&5Q'5VO2S?yg05\1S?z!&5~/!~A0!#x/3!#C&$!|h,!#jqA!%oA11=O1O3S?!z_,!zH9Q=k!2&9&!s+$!&j|%O3S?|O3g05\X!u=%Q=Mg05]=Q=LQ?yQ?|O3!u6m?{Q!2+L'=MO!2+IF!t`$O2!u385O4!&R?;!#Fs%!&:],g05]XS?}!&RG%N!&RG0mQ!&RG-RO!&RG0!s6,!&AO+!&RG-!&lm,[!sF1!&@0+!&RG-!&kU,I!s62L!sV2S!t-2W!tN2P!sF1=KQ!&R8Q!sg$Q!&R8&?~Q;jO2S@!'sS$Q@0Q<r!#@y&!$rt'?}Q?~Q;kO2S@1!sO&1!sO>mO2S@!%tq%@2!sO>nO2S@3!sO&3!6]s-!sO2oO2S@!-R|%@4!%/u$!sO8pO2S@!0_M%@5!tI>qO2S@!0\o%@6!sx>rO2S@!-@P%@7!sO>sO2S@!0Xw%@8!$4%$!sO8tO2S@9!sO&9!+,x,!sO3uO2S@:!sO&:!tI>vO2S@;!sO&;!ul>wO2S@<!sO&<!sx>xO2S@=!sO&=!}u%2!&Sz;!s$%S@>eQ@>eg05^\Q?~Q4^Q5|g05_eS@?Q1GO2S@@Q5}Q!s4$Q;jQ<rO4S@AQ4^Q!s@0k!s@&B!s@4m!s@&C!s@4nQ3]O4S@D!s@4oQ<~O4S@E!s@4p!st&F!s@4q!sZ&G!s@4r!s@&H!s@4sQ=<O4S@I!s@4tQ2bO4S@J!s@4u!st&K!s@4v!tj&L!s@4w!sZ&M!s@4xQ=MO4S@NQ4:Q@@O1S@O!~x?S@PO2S@QeQ@QQ20Q2geQ2geg05`D!#68%O!&q%8SO!&q%5S!#6G1S!#6G1S!#6G1P!#6G1S!#6G1P!#6G1P!#6G1P!#6G1P!#6G1P!#6G1S!#6G1!sF-!#LS&RO!&ahXQ!sc%!#6V$Q@OO2S@ReQ@RQ:`g05aMS@S!&mo%O!vx&P!vx9T!vx7T!vx2T!vx2T!vx2Q!vx2T!vx2Q!vx2Q!vx2Q!vx2Q!vx2Q!vx2T!vx2Q!vx5S!vxZR!sc%!#:P%@TQ5}g05bUS@UQ4Og05c[S@VQ;lQ2SQ2LO3S@WQ;{O4S@XO4S@YQ1TQ!wC-!sh$Q!sc$Q!s^+8\O3S@ZQ4PO4S@[O4S@\Q2gO2Q!&Q9'!&PV&S@!&Q90!2]J$!&Q-4VO!&C67@^!&Q-/!sd$S@_!&Q-2!0_W'2!&P-0!2b^%!sy1`!&Q-5W!&Hb5@a!&Q-;WO!&Hb4@b!&Q-+!&PV&S@c!sd'!s>'!&Q-7Y!ut:d!#RmH\Q!&L@%S@e!t%&=x!&M#@_O!'9f'!&Ly5@f!&Ly/\!w=%g!&Ly2]!w=4!s>%^!w=7h!&Ly5_!w=7i!&Ly;_!w=7j!#US/!#UM-!&Kq'd!uc&S@k!s|&!s>+!&Kq7f!v;+!u91l!#VH/!&Kb'h!x\+m!sp'!s>'!&Kb7j!x\:n!&Kb+iO!&K#%@o!sd'!s>'O2Q!&KW4k!sV&!sy3p!$Pkr>K!s@<UQ:dO7O7S@!#X9,!#fbV!%ZO$!#gj'rO3S@r!#L~%S@s!#hJJ!#gQ$LO2O3Q!%cR-!&JuT>N!s+$Yf!z=$S@t!#D0+2>f!wp'uO2S@!&W7$!s;$L!|j5!$J#-!&8D1kO!&8D-@w!s=,p!&Jf$S@x!#ON,!#t$~!#t$F!uw-Q<6Q@TQ;lO2S@y!v'&zO2S@{!v'%Q@y!v+/eg05daS@|Q@TQ@WO2eQ4Op-0g05efS@!#9d'XO3g05fCS@~!#:,,g05gGSA0!sL-SA1O4Q!sv%A1O2n!/\k'0101eQ@YeQ:`Q@\!#WI%!u2/!#>o+!u-$A2O!&P3$!s@/8\!u2+!sb'S!s;$SA3Q!7K;%5gdSA4!tv+22QA!'2]&Q4PO3SA5O2Q@]Q@^Q@_Q@`Q@aQ@bQ@cQ!#84I@eQ@fQ@gQ@hQ@iQ!#5N=@kQ!#4Y1@mQ@nQ@oQ!~o^!~4E!}QR!v`%6!}Ta!}B%!},-!ws-!},5Q!|R~!|RU:`QA3QA5!#^7arQ4HQA6!#[wBA!2a7'g05hd!zi+A2Q3>!zX~!#<t'!&a7&!#<q/b!#<q9!#=I'A7!#:r0!#lG;!{Jg!&J3,@s!&0jIA8!t=&>OQ@v!z25SA9!&Iw4kO!&Iw-@wO2!#8>3p!zg~!zgR!#4e~!#4eL!xD]!&H-I!#4N$@rQ?wO3SA:!#4F0!&<tMSA!&?Y,>Z!#;L&uQ2XO!+c&-!y=/pB1!s`$<f0Q@w!#G{&!y&'!y65!tQ%!y6~!y6Mg05j3g05j^SA=Q2!98k%3>!~I%!2or'XO2SA>g05k8SA?!#Y{%A=Q<3Q2=g05k]!sb+!sZ'!'Ln$!-}j&2Q3>Q2X!'M+&!sv$@O<!#6=aTQ4HQ?w!#6=C>!#6=&O4Q1@!#>G&!~/'U!#?$'A!5T;$f0O2SAB!#M6$A!~Y$AAQ!'N^&p+05Hf1g05l?!sq3V!sq+C!sq&1O2SADO2SAE!st$D!st$C!st$SAFO2SA!$&1%!sG22X!t=%SAHg05lfQAEQAG!sL31G!+2D%KQ2XO1SAIO2SAJO2g05mOSAKQAEO1QA!ww$1GQ2B!sY0B!s=&AKQ2!'i$$2O1i3V1y!{t$!+%?$KQADQAD!x&&ADO2QAFQAJg05mmQ!#|J42>!t2/!s19!sJ$!x2$!+`o$5nS!s7%g05o6Q2>!t[&4O2i3W1m!t]$Wi3X1n!s1$XQACQAC!tb'CO2Q<4QAIg05oZ!z^&!s%%<3Q<3!tT:@?!sg&<3f0O!'g,&K!zj&A@O<OBO<O6f0O4QAH!#Xq+!#U{&!#;A&!s;'!#Xn7!#Ux8!#Xk/!sa%!#Xh1XO!#Xh8Y!#TQ4!#Xe5Z!+o?G!sR+!#TK2!#X_+Z!ub2!s;'!#X\7\!ub9!#XYI!#X71!&zE'ALO2SA!2wW$!t@&AM!#Xs7>4O!#Xd6!#Xa/_!w31!s;%`O!#X^8a!w3B!sL%b!+sLL!#Am$!w33!#BS6e!#BS6e!#BS9g!#XF7!#BP;!#XO'k!xL2!#:T,!#XL4m!xL:!#XI&l!#5U%!s^'!s;'!#XF7n!#XF7!~u'!#8f1!$C]%@f1!$o0,AN!#XXY!#9L?@rQ!2xA-!sSA!2|6$A:!$V}4!#Y5Wj!tI0SAO!tLG>T!#N>PA!#5s&!#:Z%f!5a;$SAP!'nU,>QAP!#=>%Q!#SD+f1!+I2,>f!#G/$SAR!#Nq7Af0!#;K%I!#A:'nO1f!&ix~!&ixSi3Y3Hx!tG%YO2i3Z2HxpB013Z!#8[$O8!$&P,!#Xe-!#VY1!#VN&Q!#VI0@zO1g060?Q2jQ8!4r_$O1!#VX%O2O2eQ!#Xr/Q@ZO4!#YL%Q!#YG+[O3!sN2!#Y=+[O3SAS!#Y=+S!#Y=5\e!$,%%g060_!sn/!'OW$!sq$O2SATQ@XQ4^QATQ@[Q4:QAT!#o$$SAUO4SAVeQAVg061hp,2fxQ1\g0634SAWQ;VQ4^Q4OQ;{!}v$OO1O3SA!su$1BQ<i!v$$4@Q;yO1Q4:!s;'!sM%YQ<kQ@PQA!#q]$Q!#s31!5=q&Q!#s3-!s;$!#s3,!s6,!#s3$!s6,!#s3$!$-~,[!sF1!#s3$!$-^,U!s61!#s3$!s6-L!sV2S!t-2W!tN2P!sF2!#7^&T!#s3MSAZQ;M!#s4%!t?$TO2Q;OQ!87`&6PQ1eg065EQ;~!'2h,!7H31!0IQ-4!'2k8O1SA[O1SA\Q4^Q<iQ;R!#IU$!s4%<a!s/']!sF,3=!sF+;RQ3>!s40O!s40P!s40Q!s4,l!s~'d!sF,;T!tF,`!s='!uU+!u@'8XO1SA]!u5,^O1SA_!s_'^!sv-X!tL/;Y!s40Z!s40[!tH,!sg&g066NQ<fQ;~Q2!:B$$SA!#>{$!s],^!sk0_!s40`!sy,b!s=-b!s='g067Vg068^SAaQ<eQ;|Q3\Q<f!#j'$!s`%g!s`-e!t,0f!s40g!s40h!s40iO!};$!}8$3!s$aSAbQ4^g069JSAcg06:P!#ye%3>QA_O4Q4:QAc!~G%dQ2xQ;x!tZ%@@Q!$/<'!$/''!$-r'!$-a'!$-P'!$-?'!$--'!$,u'!$,d'!$,S'!$,B'!$,1'!$+x'@NQ!$,%12yQ=<O4!s=4!#R5%!sB8z!s=83=!s=9>!s=9O!s=9P!s=9Q!s=9R!s=8;S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=%!$5+@!s$c!tD$UQ@W!s/'ZQ4:Q@U!~G%eO3Q4:!#?D%@UO2O1QAeQ!#?W$!s%%<iQ1GO2SAfQ@?O2SAgQ<iO2SAhQ5}Q!s4$!s/$fQ@?Q5}!sV%Q;lQ8\O4!#qX$;yO!#3e$!-ev$9SAiQ<:Q4NQ5|g06;VSAjQ4<!'z]$2SAk!sw$!s9+Q!sU$O4SAlO2Q1FQAkg06<_Q1\Q!#@b%PQAXQAYg06=`Q1c!#@6$g06>lSAmQ1GQAZO2QAUO5Q!'{m&8QAlO3dQ4QQ4NQ1@Q22Q1cO1SAnO2!/$j$f1f0OL!+?v,Tg06?LSAo!$5L%R!$5L8!5R<&Q!#A?-!s;$!#A?,!s6,!#A?$!s6,!#A?$!$9v,[!sF1!#A?$!$9V,U!s61!#A?$!s6-L!sV2S!t-2W!tN2P!sF2!#A?&U!$5LY!#D7%!$5L%Apg06@QQAiO1SAqf0!'pB%9Q18O1SAr!#xC&6AUSAsf0g06B\g06CdQ<kg06DlO2QAqO2O2Q;{O3SA!9D0$@Q1yf2!#`]$u!'{[%Tf1!/]K+pB!66^%g06EoSAv!#H3%QQApQAiO4!+P74!5_a%6Q!+S#00!'r8%!uB$G3!uB&wO2O1g06H5SAxQAp!s_$g06I<!sG&yO!-][$!&F1&i3[1!$XG$[O!+_h-TQ!yy+S!yy9W!yy7W!yy2W!yy2W!yy2T!yy2W!yy2T!yy2T!yy2T!yy2T!yy2T!yy2W!yy2T!yy5V!yyZ!tn$V!yy+zQ!yo,ArQ!y7+!y-+U!y-8Q!y%+RQAz!y%/!/E',!xj+zQ!x`%QAxQAz!s\&!xQ3!xL%!+LBA!/Cw,!/Cc&!+NZ,Q!+NU$YQ!+NP&XQ;8Q!+NF$WQ!+NA'WO1Q!+N<'WO!'of%A{!|6%!+N7,WO1Q!s=$!uy$!+b^J!zU1U!zU9Y!zU7Y!zU2Y!zU2Y!zU2V!zU2Y!zU2V!zU2V!zU2V!zU2V!zU2V!zU2Y!zU2V!zU5X!zUZ!t-$X!zU+|!zUCW!zUBTQA|!#4X9!-3i%6T!#4X9|!zl/|!ss&!zl3!xR0V!xR9Z!xR7Z!xR2Z!xR2Z!xR2W!xR2Z!xR2W!xR2W!xR2W!xR2W!xR2W!xR2Z!xR2W!xR5Y!xRZX!sc%!xR'}QAqf1!xR51yf3!#::$~!x[&X!x[BUQA}!#42/!+ob+1!xD'}!xD/}!s\&!xD1!#4&B!/J3+!/Iw&!#4&4]!#4&'\!#4&+[!#4&+[!#4&-!8vj%2SB0!#4&3[O1Q!s=$!#4&N!zP+X!zP9\!zP7\!zP2\!zP2\!zP2Y!zP2\!zP2Y!zP2Y!zP2Y!zP2Y!zP2Y!zP2\!zP2!sF,=t!zASZ!vy%!$T_%Aqf3!z>86!z>$B1!z>&[!z>BX!w<&Y!w<9]!w<7]!w<2]!w<2]!w<2Z!w<2]!w<2Z!w<2Z!w<2Z!w<2Z!w<2Z!w<2]!w<2!sF-!~f'\!~fZ!yL&!~f&B2!#7N9!-;R%6X!#7N04!~0&B2!~0-B!#>,%!~04!xI47!xI%3!xI&\!xIBY!xI&Z!xI9^!xI7^!xI2^!xI2^!xI2[!xI2^!xI2[!xI2[!xI2[!xI2[!xI2[!xI2^!xI2!sF,=w!x:S!vC$]!x:+4!#7,/]!w{+5!w{'4!w{/4p!w$$!w{0!+iKHi!+iK-bQ!+u9&!#764a!#76'`!#76+_!#76+_!#76-_!#76'5!#763_O1Q!s=$!#76O!z:19f1O2!z7&^!z7B\!z7&]!z79a!z77a!z72a!z72a!z72^!z72a!z72^!z72^!z72^!z72^!z72^!z72a!z72!sF,AL!z7S_p+06`!z7+6!z7/!+zD,8!z7'6!z7/!y1$\!z73!wD-]!wD&^!wD9b!wD7b!wD2b!wD2b!wD2_!wD2b!wD2_!wD2_!wD2_!wD2_!wD2_!wD2b!wD2!sF-!#7x&a!#7xY`!sc%!wS'7!~d0!,$E+9!wS'7!wS/7p!w7$!wS-!~bH!#8x,!1~G%6!1~G$SB8!~|/!1~J%6ep!,/~'O3!sT%!#354e!#35'd!#35+c!#35+c!#35-c!#35'9!#353cO1Q!s=$!#35O!z='_!z=&`!z=9d!z=7d!z=2d!z=2d!z=2a!z=2d!z=2a!z=2a!z=2a!z=2a!z=2a!z=2d!z=2a!z=5c!z=Zb!sc%!#C\&!~g-s!z:+!+Wi0a!vw9e!vw7e!vw2e!vw2e!vw2b!vw2e!vw2b!vw2b!vw2b!vw2b!vw2b!vw2e!vw2!sF,A7!vhScp!wp$!~#':!}^/:p!zP$!}^0!w+$B8!w++=Q22QA[O1SB;g06J?SB<p!w6$!+^i%!vp$f!$5D&1g06KAQ3>QA^O2SB=!t%+SB>!$@3+!t48!x:+b!x:9f!x:7f!x:2f!x:2f!x:2c!x:2f!x:2c!x:2c!x:2c!x:2c!x:2c!x:2f!x:2!sF-K!$;P2!xIRd!sc%!xI'?QA\!xI+?p!wj$Ad!xI3!#6c,!$&u&b!#H]0>QB;Q!xS%b!xS0!+9M&O1Q!xF-!#@~$ef0O1QB>g06L>SB@Q1!8VS%9f1O!+Ol$FQ19f2O!,_T$!'/T&61f3f2O2!s/%1O2O3SBA!$;s&!sI'!+59$!s/$!+nh+9f3O!sA%!tR&SBBQBA!sB&4O!t$%!sB&g06L\!,Ky&f0!8SI/!s-%0i3\2b!#c;$\i3]2b!':L$]!s+$XSBCQ!uM4B!%NI$\!s+$]!s+$XSBDf0Q1?Q1zQ1?QA[!7zR$BEQB;!$IG&[O!'1L&!6{e$BE!uU$!s1$;O2O3d!$SL%9SBF!#ED&!su,Q2;!s2%O2dO3QB;O3SBGQ47Q1@QB;!sT$!x[3!-LA%6d!x[1@f0!xZ&d!xZ0i!xZ8i3^1b!v-$^f1QBEf0O6!#>S&l!sz+?QBE!s{&c!s{0h!s{8!#=,+f!#=,+f!#=,-f!#=,'H!#=,3fO1Q!s=$1O2Q12!tF&e!tF0j!tF3DQ!#?a%GQ!%`=2>!&69/2zO2SBI!4@I@Q!4?{E!$hLG7D!%K@$!$B|,!%L?]!'X7%D!srKm!$CcCmQAO!'EP&!%LlL!w2,!$s_%>!,=8$f1O3Q7M!$G_$f2O2SBJQ!4<8$2=f3f4O!$Gc1!$Ba4!s+$Bf0!#7R%i!%nE'lO!/b4,p+02Gp+02Kp+02O!-?S&Q!$p|'!sP%!8s|+!s5'!ss&!-Mz%g06M@!z4&iO1O!0UB&!ze+i!ze&Q2K!s8-!z7$3Q?z!s:&!zK%Q!%J1e4!$yq&!%Gq<!$OW$S!%Gq+SBKO3!up,!tx+!|1'SBL!$P7$BL!$L,%g06NR!sL&!$}c$!&R}/L!w5'2b!&Cx'l!w:%:!$G0&QBKO4!t@$K!so0!sW+!$NP$!9%u%j!s{-!vz+l!~a+MO2SBN!ye,!~k/m!sY/m!sY&O!,HE$!,_/$3g06O2QB!1ai&!t`+!$OC'1G!v=-!t#-f0O2SB!%xl$QBO!$QE'012!%MC0=\!s[&n!$P>0!s;+!$P>1!s>$70!wG+PO!$PA7!&Ci1a!#4V&b!#4KA!$PUE!~oE!#4,[!zb+SBQ!su+7G!#3H$!t+^7B!&?_0!srC!#5$;:eO7SBR!%+Ff!+OP&7BO3SBSO!$ShFBSQ70Q!%Tx'!#6\N!y/'8Q>9Q7M!yJ02=!#Aj%1TQBJQ:i!$~_+MQ2j!#6\$SB!4E@%BT!$YS5!#6l4f0QBP!zm,f1f4p+02>O!tk%7i3_!-N`$!$Qi$_i3`7!+K<$!$Q7$`i3a!s7&!$Rc$aQBMf2O6O2!~G1A`O2SBUg06PF!s=-!#3}3m!#3}0!/~L$2;!#3}&O2O6!#3'+BNO1QBUO3Q:I!u8$p!/qV0!s0$f6p+!/yM%c!-Fg&H!t&&O!-HU'S!s84U!s80!-Mw&!~K&!-Mw,!s8,1!-Mw%!s81Q!s84R!s84S!s84V!s84W!s833h!sJ4X!s84Y!s8+!-Mw&!/tw1f6!#Y_$kO3g06QVp+071p!vP&!vp&f7!#Yp$70Q;7O2SB!tl$lQ2SQB=f0!#;?CBQ!#:m;>9!#:e&!slCg06S0SBW!~&U!#Bk%!$vi%BX!%]R+2w!%]R,!%x0[6FO2!#5o/!~~B!tO$>S!~~,!9:>=E!$Z]%2S!$]r$BY!u'$!~X&6F!#9W%ZQ2=QBYQ2!~R$!#>Z+!sg0<3QAmQ1CQB=O2O1SB[O2SB\!sw+!sl&\!sl+ef5g06ST!x\&T!y2$O!1id+!s3%\!s0&O2!y9%2q!sA';7p+06!$jk1!$fF%73O!$fF47!3{C$!$fF375!sS&SB]!#<91!'R-4!sW,!%%&'!#38$B]!'Yv&!sJ+p+06S!$`l/!,P}/!u00!%C41!tg1!u<05!u<:7!u<+^!#7?1!%#W~!%#W&T!%#I[!%#F2AR!%#>?!%>n'B^!&OO$!%#F,7!3sA%!s2'p+06U!%#F/!,UF5!s+$W!{/'!zE'g06Td!$cX%eO9Q1!0MC$FQ:JQ30Q;6f!#4]&_O1Q30!0[1$f!%v,H1GQ:J!0xf'!s@28kQ8k!s[<!s%%!sS,!7b#%!#9&&0g06UmfU!/ia$fQ!/nh$!;aL$!/v_$!/|k$!;h-$!;kj$!03~$!;m{$!;s;$f5!$Hc,VSB`O1O2i3b:is_req!-2O&3bi3c!s:&wrap!s:$ci3d;is_self_blk!s;$di3e6is_wa!s_%ei3f7is_bac!sG%fi3g7is_sane!s7$gi3h8is_code!sZ%hi3i7is_wor!sZ%ii3j7is_len!sH%ji3k7is_next!s7$ki3l7is_hav!s|%li3m8is_ndi!,f/$3mi3n!sZ$le!$|9$ni3o!sI$cod!s[%oi3p;is_dist!uq+pi3q:!tK%!s:+qi3r!sO'!sd+ri3s!sO&!s:+si3t8is_extra!s8$ti3u9is_offs!-/3$3ui3v9!s_%gth!s9$vi3w!vU$!t@'wi3x!uW$!-78%3xi3y=is_window!wF+yi3z9!s=+!s9$zi3{8is_w!vL+{i3|!s8$!vM+|i3}!s8$siz!s8%}i3~!s8$!tQ+~i40!tQ$ea!tQ$40i418is_total!s8$1i42!x:$he!x]%42i437is_dmax!s7$3i448is_flag!s~$44i45;!x&&dic!tq$45i46!xr$!z+&46i47!xr$!,kG%47i487is_m!w2&48!{sq!--#%001V114814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13bi491X!uM$9p!#Oj%!#4G/:Q!#4=$:!#4=~!#4=M:Q!#3B$!y@$!#a?$c!s+$!zl%!yj%f!s+$g!s+$!{N%i!s+$j!s+$!{#%!y_$3!%-v$!}^%o!s+$!#3z$q!s+$r!s+$!zT%!|Q&!s+$v!s+$!{\%!$tz$!%1E$z!s+${!s+$|!s+$}!s+$~p!{,$!s+$1!s+$!u6$43!s+$4!s+$5!s+$6!s+$7p!y~~!y~~!y~>p!yy=A!yy&A!yy~!yyOA!yy~!yy~!yy~!yy~!yy~!yy-C!yy&C!yy~!yyOC!yy~!yy~!yy~!yy~!yy{OB!#WH%1Q1LQ!#Vc$of7O3f6O3g06WM!#uQ&72!#W7%1!#IX%a!si$f8fIf7p+06lf0!#v:%!$<w$n!3<}$1!'PT$@!$U^$!$#l&73O!$#l$O!%:p$13^p!;Es$yfI!s_$fAQ4sQ4NQ4OQAs!s2$^QAr!3F,%8!9HJ%Bb!s=&5K!s/'HQ4:QArO1SBc!#~+$SBdO2O2SBeO2O6!ts3w!ts5!#Rv'!tk+f}!th&w!th%w!th-wQ!t-'f!t-%!#nRB!#XD[8QO2SBg!#YC+!$+L$h!#XRHhQ!%jU'Bg!,6r+67O1SBiO2O3!#Xm'!#Xk<TQ2=Q8Q!tH$Q2=QA^Q2>Q8QQ!sh$!#XU/!sQ$3_!yE$Q2=Q;7Q2>Q3_!sQ$SBjO2O2e!sM,1HQBaO1SBk!sU%BkQ!sJ&O<!$hh/!#}'/fJ!1=l&6X\O2SBlf8!#}200!sG+YjSBmQ1H!{/&2!th$!xT$2!s[&O!,^;,1yf0!8{H&~!3M3+1~!3Mq$BnO!<1A$Q!$mF&QAsf0!zd5!s^&8\!$#M$!sF/1_Q2OO1SBo!sN,Bo!sN/BnQ!{+'O!$n&$!tl&AuQ1yfL!$Fk-i4:2rgpB114:O2O2i4;2R!#55$;!$Iv/!va3KQBl!-ho%!vT3Q!vO/3!vO/9!vO921!v5&SBp!v88!}h+!uy%!uq$!ue+21!ue3SBq!uh0M!$IU2!ub%!u\%!$@nQ73!-Yx%!-zU$!-Yx-!/4i%!0NR%p!0MQ$!sQ%!$@k376!#5h%r!sS$f=O!$iIP!wS1MQBlf;!wSE5!wS/;!wS-!w>%!vU2O!vU9!tM5NQBlf<!tM11!tM0B!;ri%!sL&!xp21!xp,!tU1~Q1yfP!tU7!w|S7!w|&6!w|4;!w|&!0Mi$p+078!w|%6!w|6:!$Ei&79fA!wyM!vL0PQBlf!/%?13!ws68!ws/>!vV74!vV:B1Q1yfS!vV9!sf-5!sf;3Q1yf!$y{34:!w<S;!w<&!-vK$SBs!w?/!/2M%!0Ld%p+07<O3SBt!sW%!wB5>!|@&u!sV$fEO3SBvO3SBw!wKI!$\c'!ul:1yf:!$Uj%fW!ur6!-}3P7!/1r%7!/1r37!/1r%7Ap+07@!v%$!z0%=!ul6A!z0+@fH!z0G!-{;%!toE!4M?%7!}o2;!-Rd47!4MP%!t{&!uT$!u$%<!u$6@!wn&!t3$?fGO3SByO3f;!u-9fD!-R}5:1!t^+:Q1f!<KH%!t^+@Q!0S$&!tM5?!vO+>fF!vO$:fE!-R|/!#4A%uO1SBzO1SB{Q!-S4'B!$Kk+!/-o%QB{O2f!49J$SB|!z}-!zi'Bwf9fDQB{O7SB}Q!-|x$!so-VQBl!sg&QB|QBCQ!$?N01c!#En%~QAn!#x_%1c!$?N2~!$?N'An!$?N0C!{C+!su,!$?N%1c!#>W$AnO3SC1Q8R!~>$~Q!$?N57=f0!x~6X!$E&'7<!$=1-7AO!$E&8013^QBFQBG!t='E!t=8>QB~p!|/+SC2!tA+Y!$@h&7=!t@0B!t@1SC!tC2C0QC1!#Hy%An!tC8?!uZ%!#6}1Z!$A,'7>!t@0C!uZ>fIQB~!$A},!u7/QBEQ!tl+f0i4<3HmspB214<!w|%QB;!2b~$!s3$An!s3,f5O!-YR,B{!zn&1wQBvO1SC4O1O1SC!#8[&K!zK&vf9fDO4SC6Q1TQ!-X@$BtO1SC7QC4O2SC8Q:|!sS%!-Yn$!sD%!3&d$!s6$vO!1Da$7:fDO5SC:O2SC;!$$3'C5!,lL$C6QC!-5b$U!tJ+!3X7&W!s8/SC<!s;$X!s;'O2SC=Q1Y!u%,O3SC>O2SC?O2f=!t+$<QC?g06[7p!#3s&9QBv!te$!w_,?!$6r&C@QB=Q:!u|'t!sQ'!#Ng%!$&`$gQC!3#4$6!%jH'!sh%LO2SCA!#xN&!s>'!%jK6!{U%!&;g4CB!%jN-!sd%SCC!%jQ17!/d2'2!%iW/7!4Ym%!sy1D!%jT47B!&?|5CE!%jW:7B!s~2!sU$F!%jZ'!|Y%!ut$!+^U%!s>,!%j]67D!ut:H!%j`X7!2Xi+SCI!&DU$CJ!tC&CI!&DU?7J!sb+!&DU6CK!%jr-7G!wW%L!%ju17H!wW4!s>%I!wW7M!%jx47J!wW7N!%j{:7J!wW7O!%j~77!-RD&SCP!sp&!s>+!%k%67O!%k%7SCQ!%k+C7S!xv+RQ!$%Q-SO!$%Q8U!xv:S!$Ar'7Q!}Q+T!w80!42p$!$Au4S!#6b&!sy2U!%l,'7!%{O'CV!sd'!s>'!%l067W!sy:WQA8Q!&/a5!sW%!$,]1!uj+W!uj&!&A<$CX!$%N'W!#6+$5O!%g]~!%g]R4!,c-,!s|$4=!|f'@O2eQCAQCBQCCQCDQCEQCFQCGQ!}~JCJQCKQCLQCMQCNQ!z~2!&LU6!zZ+!{/0O!{/:Q!%s28!zx/CRQCSQCTQCUQCVQCWQA;QA<f0QCX!$-?/!42b%!wo1!&-_~!&-_Qp!wa,>QC@QB[O2SCY!#5b%Ze!$6L8!#9|&SC[!}f0A!}f:C!sV+\!{s3]!#HC%!#bY2!$K<D!$=3\!$H7$>CQ>@O3SC^!s='>!s7$!&BT%!%u7H!s`%7BQ>S!s^%C^!#bi,!$6$%!tx^C!$>4&DO!&Nk%!t@+4rO3SC_!tuNC_Q?w!sl/>CQ7!#dk-!%uvP!$>''jQ2jf!4Z[$!,s]$C`Q2>Q4v!s4$!,sf+ARQC!+m}%!sb'>E!7Rc$2>f!6zm$SC!:UO&>QCa!&8e%!sN$!&oF$O!$8W4Af0!y~/A!s0&!$<\B!u60!s[$?O!#lH$SCb!td%C@!tZ%CY!t]$b!tR+eO:Q:`QC=QC>Q:Np+!0|&/p+07<Q!#Uy'p+06jfhfg!#D7&W!sQ$!|:$!s8&Z!s84b!s8-!#k\A!,5`VBhQ4k!,z\,4Q14Q!:8O'Cc!+$}+6!#jp<!#l7%QCc!'e6,!#jd'!-Yl';7Q8^!-YW$3aQ;7!s/&BzO1e!ue&:OQBzQB!2se$!ux&!0}n'2p+05Vp+05R!sB'i!v<,!#9@|CPQ!#@K=!#8Q3!$@F%!#pRZh!x3h5Q15QA]O1SCd!x;'e!$K=,!#4@%!+f&92O6O8!tYh5Q14Q!tQ,f!tQ6dO8!#qe<pB!$D?4T!z0-eO3f!=6[%!s<-fO3f!~~&O2!$DS2!$f''kp+07V!#H`$gQ2=!s8,Q6!2?,'!s@3!#4++!#=Q~!#=QU!v5+;7g06\!//$$!ua0!#Ot%h!uG,!7#F+!va0!sh$]!1`9%!sV3!v9%!v{'eQ3jQ;7!sF&!}@$!s9$BzQ3kQBu!s7$ODg06_6SCi!#c`%VQ8=QAreSCjO2SCk!$}K-7;!$}K/CbQ!$}<,!#7A$!$}<+!s6-1l!s615D!#3>%Q!$}<,!sF-3H!sF13U!s615I!s62L!sV2S!t-2W!tN2P!sF2!#E,&>!$}<X!#9E$>!$}<%g06_TSClQAbQCj!zQ$1Q22g06`XSCmQAa!u7-!#LK'!734+3\O2SCnO2O3O1SCofRQCjO!&Jm$@QCo!$^1'@QCkQCoO3Q!x++WQ8>!x+%pO2SCq!x+0<!%&Q77@O!%&Q4!s;%!x;-@!x;2@!x;2=!x;2@!x;2=!x;2=!x;2=!x;2=!x;2=!x;2@!x;2=!x;5?!x;Z>!sc%!%3^%!x6&p!x6+!$cM'!tB$A`O2O1SCrfSQCp!wl,r!wl/qQCrO3Q:`!:Si$7Af;O2SCs!~w$!#pu,;!-jD$CtQ!-jD&7!3WM%SCu!sP3FO2SCvQ!-jA,7A!$uh&7!3WS'SCw!s_3HO2SCx!u@$!$|x%!{^$!uM+>!$q=&CyO2SCz!sm%{!sm3KO2SC|!sm$!$qT+!sc$Cy!v2%}!s`%~!s]0OO2SD0Q!-jb,7!3YZ'!u,-D1O2SD2O2SD3O2SD4O2SD5!#5[%!=4?&Q!#mQ%!%#D'7>QCzO2QC}O2SD6!16t%1xO3SD7!tU,<!$#/,D8!#LU%D9!#c;$!t{-4sO2SD:!$2y/AO!$2y+!v124wO2SD;!$1[+!3X_%SD<!sP3yO2SD!#i&$N!sP+SD>O3SD?!sS3|O2SD@Q!sD%A!sD3~O2SDBQ!-q\&!tC,C!wx30O2SDD!-qY$DE!sD36O2SDF!9&d'7!:1|+SDG!sP07O2SDH!sP27!sP%IO2SDJO2SDKO2SDLO2SDMO2SDNO2!$52'fX!vy&O!s6$F!$7#4BO!$7#2SDP!$5r-7=!$7g$DPp+01QQDOfPQ4sQ!$6D%D:f2!$7H+;{O2SDQ!s@$:`QD<QDN!t[0!x#$R!t[3T!tX&!tS/S!tS3wO2QDSp+01MQDRfPQ4wQ!$6i%D;f2Q4wQ!tH-?QDM!tH0!xw$T!tH3N!tH6U!tH3yO2QDUp+01IQDTfPQ4y!$8F,y!$8F%!tX%=f2Q4y!tX/AQDL!tX0!y|$VQ!t65|!t6+EQDVfPQ4|!t6-|!t60@f2Q4|!t6/CQDK!t60!zn$W!uh2!zy%!uh2X!tX3~O2QDXp+01AQDWfPQ4~!tX-~!tX0Bf2Q4~!tX/EQDJ!tX/!{v%Y!tX/5!#qj'SDZ!tL250O2QDZf|QDYfPQ50!tI,50!tI0Df2Q50!tI/GQDI!tI0!|{$[!tI/!|\+B!}-+!tX'\!tX36O2QD\p+04mQD[fPQ56!t[-6!t[0Ff2Q56!t['!tR/!}}$]!tR=7!tR/^!tR37O2QD^p+04lQD]fPQ57!tR-7!tR0Hf2Q57!tR&!'NF1Cse!vA$5QD9Q:`QCuQD4!tv0CO2SD_!yG2!#;d$?!yG1`!ts3CO2QD`fxQD_fPQ5C!tp-C!tp/Ctf2Q5C!wy-CwQD3!tU0FO2SDa!tU2!#<i'B!#<i'!3l:'!td'b!td3FO2QDbftQDafPQ5F!td-F!td0vf2Q5F!td/{QD!#6E/5HO2SDc!td2!#=n'?!#=n-?!#=n&DdO2O1SDe!tr,f!s{&22Q!#Ex->!#Ex->O1Q!#Em&Q!sX&Gg06a^SDg!sW/CQ2D!s]12SO2SDhO2O2SD!'o|$F!t=%f0O1Q!tX'2!/Ii&!sv6CyO2O2!sa/!sL,?!tD5!#xE&!s$$1SDj!t:&!t73h!sx,!sJ$!s{6f!2ed$!sa-!&4~&D!'4?$CyfDO6QCzg06b;!u0-Cy!#oS+!u}'Q!#oP-!#Xm$!#oP4@!vR+k!#ec0!'es+!%2J1BIQ4d!%2?_!#XB87GQ>I!%?Kbj!%@?9m!%>cO^!'hh,TQ4pf2!#q8&f1f2O3QBJ!vI0!%>B2^!%,,$D!7p/%Dk!|%,@!|%&fEfF!%-h&pB213_O3O6!{y4DhO3g06cN!s:0!#o=2!x93l!xi0@!xi:!$-9&SDm!#kN1DnQ!$x^W7I!%6S+I!w6C!v|'8Q?f!#Y\$4pQ!/Ms5!uo%B!%0\$N!#Yj&i4>!%1s$6!s{$4>i4?!s7&6!s7$?i4@!s7&!#sy$@!vT0DlQ!u\[!%7d<!zZC!%A\-!#m$-R!vJM!+f}$S!#4P$!vQ$7K!vQ4DmfG!#]3-4>!v1%!u~%O4O6QDcf1O6QCxf2Q5H!#8G-~QD1!#8G/KO2SDo!#8G2!#NH,?O1Q!#88$!#:'-p!#87+!#OW/A`O2SDqO1SDrQ!sL&GQDq!#6o/!#9A/!#RX$!#6U3NQ1@QDrO2QC}fAO6QDof0O6QC|f2Q5K!#?o6OO2SDs!#<H5W!{w'!#P+$!#<H3t!#<H2OO2QDtfkQDsfPQ5O!#<H,O!#?x/0f2Q5O!#?x1QD7f4!u>$:!&cw&!#TR1!#TH&QD!48-3!#T97!sN%!#P:1!#T&$5I!sk7|!sA$L!sA-!#:9$!#S76!t'-!uO&2QD9O!$W^&!u1;3IQByO1SDu!u9Ju!u9?u!u9=u!u9Gu!u941!#U9,By!#To'Q!#TW&!uW&Y!sl$QByf;O3ei4A4G18'!|Z$Ai4B4G22!s4%B!xK&:`QC8QC:!#U:%8}g06d\SDvQC4O1QDvQC7O1SDw!uD,!2}['!sI%8~!sI&xO3SDy!tx&<2Q3Z!s?&z!s1$!0bo$<2QDzQDzO2SD{O3SD|!#pF$8}QDw!#Vi$DyQD|!|A$!t8&Dx!#pj'D{O2!&h|%f8!{d$!#dE,!s06p!$Ph&:Q!$:H$;5!s\2!sC$O3!#qD~!#qDP!#87B!#?:B!%IR/!#7OB2=f0f!#n1&;f0!v6&TO1O1!#7:+!#mG~!#mGM!wQ/C[QC]!$3U:CO!$3U4C\!%:40!#|V%aO!%:4]!$+L&Q!$+y-!0y7$!$+y4E!sS&SD}!$0n1!$0P&!tw%D}!%7t4!<w'%!s2'p+06c!%7tICZeg06gMQ!#pj%j!#~t0!=CG+!#~q-!sE'!#4%$E!sb'!#o7'!$#E0!s>,!%@`&SD~!s]-N!s]:!s>+2R!#5<&!&yp%!#ob,!}_+O2SE0!si/E!32-%SE1O2g06ggQD~QE1!|OC!&|n[@!%EOH!'>c$!&|k,!#AfG2=f0QAP!$,F%QQ>XO2!}N-!#n>'!}N'QD~eO3O3!0Ns&QB}!/{B'i4C4Hfr!$e8$Ci4D4G26'!s4$Df1f!0:mDZ!sLG4;!sL7!/x`-!s+$]i4E3HM!s9$4Ei4F5E!%61$214Fi4G3Hml!s3$Gi4H3Hm8!s3$Hi4I2E!#D@$Ii4J4Hput!s4$Ji4K2!0O8$4Ki4L2r!#:p$L!s+$!$OE%i4M4__rc!s:$M!t|$<i4N4Hinv!s4$N!u2'!0<q99i4O3Hfr!sS$O!sSEP3H!>-/$4P!sSC!s+$2!vZCi4Q4Hsok!u8$Qi4R3Hfb!s3$Ri4S3Hv!s3%Si4T5Hpin!vo%Ti4U4Hsc!w4%Ui4V3Hs!u|%Vi4W3Hnz!s3$Wi4X3Es!s3%!1RQ/6!0\F'!36m-O3O3g06hA!sK,!sH2f0O5!47V%{f0O1i4Y1sn200114Y01021112I1113Xi4Z2s!tp%Zi4[3Hlr!s3$[i4\3C12!s3$\i4]2NB!s2$]i4^2NH!s2$^!$d3Q6!5nU%6!5nU36!0`z%!399,FO3SE2!sT&!v2-IO1QE!21sGei4_3P2!%#v$_i4`3P18!s3$`!x`+!0GO:4a3P2!}k%a!}7Ci4b2P!}=%b!sREc3P2!%%_$!0PKD4d2P!%&E$d!{]Ee3P!-3a$4!0PJD4f2P!v%%!0PHD4g3P13!sS$!0PGD4h3P2!%'|$!0PGD4i2P!w&%!0PE?!#3K$j3Cd!%B+$ji4k3C!%C_%k!x9El3Cto!sS$l!taEm3Cti!sS$m!sSEn5Cout!%+A$n!sUEo4Cin!sT%!0N;D4p4Cna!u-%!0N=D4q4Cao!s4$4!0N?D4r4Cn!sT&!0N@D4s4Cna!v3%!0NACi4t4Cai!t&%t!sTEu4Cn!sT&u!sTEv3Co!%I5$v!sSEw3Ci!sS%w!yuC!s+$_!s_$`!s+$!0[|C!s+$b!sLH!~FD!s+$d!sLHe!sLHf!sLHg!sLHh!sLHi!sLH!0[6Ci4x6Fdis!|b&xi4y5Fle!|C&y!se'!#5[<z6F!%TK'4z!sVE{5F!%Ti&4{!sUE|5F!%QP&4|!sUE}4Ffl!#9v$}!sTE~5F!%Vh&4~!sUD503F!0\C$50!sSE14Fb!#60$51!sTE25Fjta!w;$52!sUE37Fm162!#:u$53!sWE46Fn!%Xo&54!sVE5!xs$!sU%5!sUE66Fflush!sV$6!sVE73Fsv!sS$7!sS?!z_$582CR!sR$8i592WI!s2$!0DrCi5:2R!sR%:!sRE;2C!sR%;!sRE<2S!t^%<!sR?!4U?':i5=2PC!sX$=!t+E>2PB!sR$>!sRE?2PX!sR$?!sRE@2PS!sR$@!sREA2PL!sR$A!sREB3PNO!sS$Bi5C3PN!vf%C!s`C!xfED3G!#Dy$5Di5E3G!#Dy$5E!tbEF3G!#Dy$5F!sS+!zJ<G2G9!sR$G!sREH3G!}&&H!sS?!u6%I2G!sR%Ii5J2G3!s2$J!u4EK2G1!sR$K!vB?!sR%L3G!#EY$5L!u4EM2G!va%M!sREN3G!#EY$5N!sSEO3G!#EY$5O!sSEP2G!wb%P!vaEQ:Xwbits_rngpB215Qi5R9Xwrap!s9+Ri5S3Xfg!sz$Si5T3Xbk!s3$T!w2EU3Xh!#7K$U!u0EV4Xms!t6%V!sTEW4X!0nO%5W!sTEX3X!#9R%X!sSEY6X!%dP'5Y!y<EZ5Xli!%fK$5!#X+Ci5[6X!%fW'5[!t,E\5X!%e`&5\!sU?!xC%]4M!v7$215]i5^6Mmap_W!s6$^i5_!s6%P!s6$_i5`!s6%S!s6$`i5a!s6%Z!s6$ai5b!s6%f!s6$bi5c6Mleftc!s6$ci5d5Mou!s5&di5e3Mfr!s3$ei5f3Mzs!s3$fi5g4Mo!#Y\$5gi5h4Minp!s4$hi5i4Mwin!s4$ii5j6M!#A%%215ji5k5M!#@a$215ki5l5M!#<&$215li5m3M!#W'$5mi5n4Mrod!s4$ni5o3CSb!s3$oi5p5Csp!$pD$5pi5q3CP!v3%qi5r3CI!s3%ri5s3CI!v=%si5t3CS!s@%ti5u3CS!s@%ui5v3CSI!s3$vi5w3CZ!sM%wi5x3CZO!s3$xi5y3CZ!sM%yi5z3CZ!w0%zi5{3Cf!sZ%{i5|3Cf!t%%|i5}3Cf!sZ%}i5~3Cf!sZ%~i603Cf!wa$60i613Co!sg$61i623Co!sg$62i633Co!sg$63i643Co!sg$64i653Co!sg%5i667Cnofas!w\$66i676Chook!vz$67i685CTOT!yp$68i696C!#?m%2169i6:3CWB!s3$:i6;3CP!sP%;i6<3CI!s3%<i6=2C!tN%=i6>3CZ!tu%>i6?3Cs!xr$6?i6@4C!zu&6@i6A3G!#cJ$6Ai6B2HV!s2$B!|kD6C2HF!sR$C!sRED2HX!sR$D!#4xC6E3HRC!sS$!#;gD6F2HM!sR$F!sR=i6G3HE!vC%Gi6H2HP!sY$Hi6I2HE!s2$Ii6J5H!%ps&6Ji6K1!tS%Ki6L1!t2%!+mn$[!tJ$?i6M1c!s=$!#bw$Yi6N1v!s7$No").
Qed.

  Theorem arm_TYPEDO_sim : arm_stmt TYPEDO.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TYPEDO) with (arm_TYPEDO ivar_16 (cv_flush v)).
    exact (typedo_core v s c r R M C (or_intror Hmode) HE HP).
  Qed.

  (* [comment removed for export] *)
  Theorem arm_TYPE_sim : arm_stmt TYPE.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) TYPE) with (arm_TYPE ivar_16 (cv_flush v)).
    unfold arm_TYPE. cbn [iv_flush_exits ivar_16 andb].
    pose proof HE as HE0. destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    destruct (Z_lt_le_dec (cv_flush v) 5) as [Fl4|Fl5].
    2:{ (* E8c (      ): Z_BLOCK / Z_TREES: TYPE leaves (+ 0x5dc -> + 0x2564 -> the leave) *)
      replace ((cv_flush v =? Z_BLOCK) || (cv_flush v =? Z_TREES)) with true
        by (symmetry; apply orb_true_iff; unfold Z_BLOCK, Z_TREES; destruct (Z.eq_dec (cv_flush v) 5) as [E|E];
            [left; apply Z.eqb_eq; exact E | right; apply Z.eqb_eq; clear - Cflush Fl5 E; lia]).
      assert (Ef5 : (cv_flush v - 5) mod 2 ^ 64 = cv_flush v - 5) by (apply Z.mod_small; clear - Cflush Fl5; lia).
      arm_symexS ilS 8%nat [false] [RVal (EVar 45%nat); RVal (EVar 46%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 64)] v r
        [(cv_flush v - 5) mod 2 ^ 64; ir_ret r mod 2 ^ 64] NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5dc))) M s6u_rom) R' HR' Hfr Hms.
      45: (symex_auto; try arm_side).
      44: (symex_auto; try arm_side).
      43: (symex_auto; try arm_side).
      42: (symex_auto; try arm_side).
      41: (symex_auto; try arm_side).
      40: (symex_auto; try arm_side).
      39: (symex_auto; try arm_side).
      38: (symex_auto; try arm_side).
      37: (symex_auto; try arm_side).
      36: (symex_auto; try arm_side).
      35: (symex_auto; try arm_side).
      34: (symex_auto; try arm_side).
      33: (symex_auto; try arm_side).
      32: (symex_auto; try arm_side).
      31: (symex_auto; try arm_side).
      30: (symex_auto; try arm_side).
      29: (symex_auto; try arm_side).
      28: (symex_auto; try arm_side).
      27: (symex_auto; try arm_side).
      26: (symex_auto; try arm_side).
      25: (symex_auto; try arm_side).
      24: (symex_auto; try arm_side).
      23: (symex_auto; try arm_side).
      22: (symex_auto; try arm_side).
      21: (symex_auto; try arm_side).
      20: (symex_auto; try arm_side).
      19: (symex_auto; try arm_side).
      18: (symex_auto; try arm_side).
      17: (symex_auto; try arm_side).
      16: (symex_auto; try arm_side).
      15: (symex_auto; try arm_side).
      14: (symex_auto; try arm_side).
      13: (symex_auto; try arm_side).
      12: (symex_auto; try arm_side).
      11: (symex_auto; try arm_side).
      10: (symex_auto; try arm_side).
      9: (symex_auto; try arm_side).
      8: (symex_auto; try arm_side).
      7: (symex_auto; try arm_side).
      6: (symex_auto; try arm_side).
      5: (symex_auto; try arm_side).
      4: (symex_auto; try arm_side).
      3: (symex_auto; try arm_side).
      2: (symex_auto; try arm_side).
      1: (symex_auto; try arm_side).
      all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "TYPE LEAVE LEFT" G end.
      exists R', M, pc6_leave. split; [by_run Hms|].
      cbn [arm_post aleave]. split; [reflexivity|]. split; [| apply MFRAME_refl].
      split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl|].
      symex_reg HR' (27%bv : reg) as G26'.
      unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r].
      repeat match goal with |- _ /\ _ => split end;
        try (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end).
      rewrite G26'. apply zw_neg_mod. }
    replace ((cv_flush v =? Z_BLOCK) || (cv_flush v =? Z_TREES)) with false
      by (symmetry; apply orb_false_intro; apply Z.eqb_neq; unfold Z_BLOCK, Z_TREES; clear - Fl4; lia).
    assert (Ef5 : (cv_flush v - 5) mod 2 ^ 64 = cv_flush v - 5 + 2 ^ 64) by (apply zmod64_neg; clear - Cflush Fl4; lia).
    arm_symex ilS 6%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r
      [(cv_flush v - 5) mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5dc))) M s6u_rom) R1 HR1 Hfr Hms1.
    all: try arm_side.
    assert (HE1 : ENTRY v (mkW s c r) R1 M).
    { split; [exact HM|]. split; [exact HRC|]. split; [exact HX|].
      unfold LREG_arm, LVARS; cbn [w_r]. split; [apply (LFIX_frame v R R1 _ HF Hfr); reflexivity|].
      split; [regs_via Hfr | intros Hb; rewrite (Hfr (27%bv : reg) eq_refl); exact (G26 Hb)]. }
    destruct (typedo_core v s c r R1 M C (or_introl Hmode) HE1 HP) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [| exact HPOST].
    eapply msteps_trans; [| exact Hms2]. by_run Hms1.
  Qed.
End ArmTYPE2.
End FXG.
