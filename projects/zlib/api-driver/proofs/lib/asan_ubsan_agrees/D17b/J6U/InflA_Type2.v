(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Type2 () := KReplay.lz_vm "#'6KI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3J6U8InflCtx63icv00!sw\8ZlibSpec6zmodel<InflateState=i!s3%_state!t4{5icall!t+}regs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vz^!z/54ictx!sxqLMEM00K!xnx2iw01C!t{nRETC!svn2LXC=!stc;InflA_Type2:!s2,3FXG7ArmTYPE4JREGC!w%k:!w%&Inv4RINV!v/n5cv_NI!swsO!uqxCINV!}325Logic2or!}M4!s@&eq!s@/!#3g3Z00C!{ox7is_mode!t+y4TYPE!t%y6TYPEDOC56Stdlib6ZArith6BinInt1Z2le!#7W=Z02!vn{r_bits!xT83and!x7^!#5z6FIXC8!u?[PropExec4getrK!#9HC!#:],!uK-4True01C9!tTZ2E1:SymEx2Expr2zw!w_}hav!{Oz3w_r!zI<3add!#4hqP!~mz6ir_put!wI~ol!v&sI!#5q{r_next!#7W9x00I!}0[6CatSim6msteps!~qdD6U6Segs6u8s6u_segs!~sfmkstC!~s@7Z_to_bv!u5l7s6u_rom!y8n8arm_postC<!szc!#B-=8typedo_B!u0ocv_flush!szn6ic_ret!y4\5Hoare6ret_ok!}~rR0!z+A4BvWf!tBoic_sp!wwoIMG6_TOP!szn9INF_FRAME!s{n;INF_SCRATCH!x3rsp!#Bp=t!#;i<pow!sC<6modulo!#CU?1!y/rZP!v7r!swp4ic_S!svocv!svp5ic!#=,^!sw9P!swsWB!xRr!swuN!#4Mnic!#9Fs7ic_TOT!w`o7cv!sys8ic_hooks!werfa!sws!#:~n6cv_opq!sxn9ic_nofas!#G:8!#Op$!x#o6ic_o_Z!sxooffimg!trtS!sxtI!sxtP!sxtW!#3Qqd_fZ!#VG^6SymAux3se!#?m<3sub!u,uS!syuI!syuP!syu!xquZ!vjuZ!vjuZO!syu!vjuS!uouS!y[uS!uouI!ttuI!ttuP!syssp47!syn9ic_Sbelow!s{n6lm_ro!#a<jRod6:rod6_clear!tvn5lm_sc!swe3IS6;is6_scalarsK!#;#Z3J6S8ISLayout7is_ptrs!#RX]!#d+?9iset_head!t-y3w_!#H]rh!#h$n7lm_lens!#?u_MemRel5cellsK!$&m:3nat!$'|-!sE7!xSm6ZIface7arr_ge!#lX{s!v[%!wVqwork!u#}!t+`!u#58lm_codes!u$y8is!t,b!#7@8winC!#zZ7not!#3p{_wind!#9[o5lm_in!wA{c_in!#u}{3w_c!xCro!tz{9ic_outbuf!x&rz!{>o4izs6!torf!#?Qn7iframe6!#6-qoutc!#:^e4cell!yVy6ir!z[`!#6u8leftc!u#y7ir!t,$!u$rmap_f!wqf6mapped!tlvZ!szvS!szvP!szvWC4!#\;%5Lists4List2In!$GH;4prod00K!sFA!#tbn;saved_slots!#|5@;bv_unsigned!#^c<op!$Kv>Z03!|m{s_wrap!t+y8is_wbit!#Bqy4HEAD!t%y3B!t$^!yD59live!$C>}8is_flag!w/z5ir!#Cc{6ir_r!#M-z6ic_msg!t'y;is_havedic!#:=n5bk!$1b^!~MDbac!t+z5FLAGS!#L<78eq_ind_r!#7I<list01I!#8H&9micromega:ZM!s1';!#65$!u$$!$Y#=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!$Ld72eq01!w,=bool!#>~>!sF$1!tZA=!tZ0C!yu<4fi!ts4!zz32K!{nM2!wRD5Psatz06!sOK4!xo>3Pol!xmF!sp&!u>O1!}f@2!{JF8!zwE2!zwI1!wf<!$ec&2!#CR;=pow_lt_mono_r!t>I5!st<>pow_pos_nonneg!sN<:pow!sJ&!vf@3!vBE7!#8mk!#d'-le!#?$y:ic_next!#@1{;ic_avail!t0~!u9&!#\#{<!u:+!t1|;ic_tota!vE}<!t0+!u;|8ic_adler!u8}data_type!#A`76!#A`$!$7W75False!$hG>!$sx+0!t+89!sh$_in!#QA=div!#52<mod_pos_bou!sj>6shift!$_H<4la!sd>4ones!sD<9bits_inj'C!#<2;andb!sg<7testbit!#=8'!sG&:!s,%_dec;Z_lt_le_dec!wP26Specif7sum!#>s$!sm+4Bool!s'$;andb_true!$bD==ones_spec_low!#7<D3!#@+A2!tW6<!tW$f!xb$!tX=>!tX,high!w@=land!sN$!sI<;!xg%!sKA!sn%!xS@?!sn&div_pow!#<[<9mod_small!#C}73and01!xy=!t-%!tV=Bdiv_lt_upper!{[&!$]-~7r_drop3!#P^d!t3%rmLib69LMEM_re!#Uvm!#=p%3ar!#6$y!$%F$las!$^;\7CatExec6wbytes!%+j:?!s<26BvBase=Z_to_le_!sc%!wWpA!wW$store!$,|%!#F\E6!#6m<of_nat!#5f;6lengt!$PVe4IS6h>is6_upd!wc$_h!#LW59SatDivModCZ_mod!#En%!#Eu<!ua3!{ff3IS68is6_SIZE!vX<8eqb_sp!#843!vZ,7reflect00!sk<3eqb!%4ex4ares!%/zz!t'%!$4=~!#cx}6STORED!#4~r7Z_TREES!w8~!%$Xm;!t'&Arms;fixedtabl!$/$z4LEN_!t%y5TABL!%,Oy9ic!zI$!#g,m!yC&FMSG_invalid_block!#IM@sym!#?p<eqb_neq!#6LBdiv!#6LS7!#AQ+!#vN$7ListDef6Forall02I!$TraEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkE!#;d;3app!t5i6NoVal!#>jq4famA!u}jF0'K!xYo1K!%Gv?5Instr;branch_!sX$3K!%3>h4e!#hU$!sto:!stp;!stp2!w0T2!%7Hjed!#3FB1!~Pf9scs!~Qo=!tj%_of_rev!wRp3!tpi7pins_okI!tjo0!#VGD4!y/kvv!v#i8vb_goals!#HS;3nat!#9N`!t<-f!t<&!x4jrg!su$!#<1e6region00K!srm!}Qg7flat_ok!#<0<snd!t6f6sok!t5@fst!#TsJ>Riscv!sE+8!#Sr$ok!xci>symex_!s{+!}&5;ZifyClasses;rew_iff_rev!#fV2Peano2le!#~a7!sk/5mkrel!#Dn24Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!$'U8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@Eap!$sN<6to_na!#9Ti8!~T&!#3Ki;!yf&ound!#Dlp3ilS!#3Ue9sym!%f~%!#BRp<!#66fsentry!#66h!sr&1I!vSp!#M&f3run!z,j!uZ$!ti%!#8nfregs!#6Za!wE+!#hu$!u]h6reg_i!vRj7changed!stjsr_pi!$h|a!st%5sr_i!#<mginv!x4i4s_pc!snf9mem!#J2d!vF+_log!%eJ=N0!%KWA5bv_eq!#jdrmode_h!#]2k4Prog3blk!#h`x7codeptr!#hcz!%yc11!#;Tp6disp6u!s{e!$Vq+pc6_di!%PfkRod67arm6_pc!$?o9x01C!%\wa<!%\w$_tra!$rSo5ENTRY!swn;same!#e2$!$pGoM!%Sir8LREG_arm!zoq:RETC_other!t#q9!t#$!#~Q_!s~88LX_step!%ezy4SYN!%|fn8fl_guar!%%ky6LENEXT!v&zDIST!$S4;!~9%!#Bpf!%#^$!sp^!#Ik,6szwrap!tfcAux>!sp%32!$1t$!w%y;is_self_bl!$XBy=!$|;'!t2$!$#I;mul!}_q<!#5Y$!#Wj$!t%q;!t%&ref!$6T82or!%/g3!s@,1!&/0~!&/0'<t!%l0%_t1U!xJl!#}$&InvC5pinvc!t%tArms:arm_!&%G%!zUx7ivar_1!$|soLVARS!t}l!&0O,5LRNGq!t$w4sinv!t#xx!t#o!z4/4bcnt!u%xc!u%zW3WCL!#:f75proj1!yIxS!yI|W!&:g^!u%?CROS!|Nx9!|N$_i!%blf!#9Y/!#u7$f!#E=i4IS6h:is6!$>w&!#5Pys!$Dd$!t+|dmax!t+y8is_che!$qVz8is!$Y5$!t,}wsiz!${&}w!&7x|!t,$nex!yO~!&5b_!t+D!%&F|9!%J<$!$J`^!t-Doffs!$~Dz8is_extra!t,y:!v=%c!$Fj{;is_dist!t0}!u9&!yY}!u9'!t0}8is_!wJ~7is_n!$o%{!u3$di!#:T~!#68|!v9$!#67n!#Bl-ARRB!u,}san!$QVzis_was!x>~ea!$kF=eq_decC;!tLZ!#T7B!&A5&A!uVl!#R|-8NEEDBITS!u6|!&^E`!#Rz49pc6_leave!#qlx2iw!&'-o:LREG!u#%!y:~!y:%B!t0|!#[I+si!#k~q?!&Jd&_rebas!vD}>!#[P+_run!zRoloop!u:$K!}[w5istop!#x/r@!#s6,!$9W$!w?{@!w?-!{o$!$a%~!%N<y5CHECK!t&y:irset!#Jt}!t/&!#M'o!$`#%6!#mp$!zYqA!#no'of_mod!t-s8mod64_nz!$O$D6!$Zco5!$VYS!$Js`!%^8$<cell_read_at!&]Td3rdn!%<bC1!$xQRbytes_le_to_Z!%%'<!%+Z$!#wX$!#d6;2!$90h4RVal!$Bao6!stp@!ydG5aluop07!|Pq9land7_mo!#G?=mod_le!#3wr9!~x&i!$I4q7land_m8!#}Ti4zalu!tpq:!%0w+!ts\3J6S7InflMem>zalu_srl!#~U%!#>=z?!#>=-ast".

Module InflA_Type.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflA_Type2 ()) [] "#C@@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4p'5g0000g001AS10g002gg004ES11g005cg006OS12g006mS13g007RS14g0087S15O1O1S16O1S17g008\S18Q12Q14!s%4!sR&9O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@Q1?g009?S1AQ!sv&:!sd%BO1pB1000S1Cg009af5O1g00;3S1Df6g00<ES1Ef5f4f3O3f1O3g00=`S1Ff7Q1Ef6f5f4O3f2!s?$?0S1Gf8Q1Ef7f6f5O3O2g00@>f9Q1Ef8f7f6O3f5!sS$AhS1Hg00CAS1If:!tF$DRS1Jf:O1f7!sJ$EcS1KQ1If;O1Q1Jf;O1f9!s@$G<S1Lg00GVS1Mg00H0S1Ng00HNS1Of;!st$IlS1PO3Q1MQ1NQ!s=+KGS1Q!ti&LdS1Rg00M@S1SQ13!vv+Tg00M^S1Uf:O1!sQ$O<S1Vg00OWS1Wf>f:O2Q1V!t'$?g00PgS1Xf:g00QnS1YQ17Q!sx&3Q!x@%ZO1S1[O1S1\g00RQS1]O3S1^!t+$RmS1_g00T7S1`g00UUS1aQ1Ef=f<f;O3O1S1bO1O1O3!tD+Q1Xf:Q!t:0!x}$cO1S1dQ!t,%eO2Q!t$$VoS1fg00WLS1gf>!v%$X]S1hQ!t#$2!t%C!z5%!v@,iO1S1jO1S1kO1S1l!t>&m!t>'Z:S1nQ!u'Gc!sw%o!sh&p!sh$Q1U!sc-!s`7!t\%!tU$qO1S1rO1S1s!sk&t!sk&fg00[XS1u!uh&\iS1v!uh-O2!s$%g00^GS1wQ1@!s%$wQ1C!s%$w!yR$NQ!xj$^aS1xg00_jS1yg00a<S1zp,2fxf>g00bCS1{Q1>!tm'!s%/3!s+-4!y-'!s/%!}u$|O1S1}!uf$!s$8S1~O2S20f=g00biS21O5Q!tK'2Q!tF$f0O2S22f1Q21O5S23!|9$d:S24fBQ1EfAf@f?O3S25!sm$eNS26g00g4S27fBO1Q25O2f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f4Q1Wf@f<!{|-Q1Xf=Q1^!wQ&`Q!{8%@f?f>!{8$28!y36=Q!zr&Q1fQ1gfAO1Q1hQ!sR$2!sT7!z0%Q1nQ!sv;!yh,!sH,!sE-!yB+Q1u!t=%v!t=-!y8'!s{0>!uM225O1S29!tM6>!uE2B!uE&9!uE8>!uE0!sv:!uE-9!uE3>!uE2B!uE&9!uE1Q!{P@Q1xQ1y!yt+BQ20fA!yj$Q23O3Q24fFQ1EfEfDfCO3S2:fAQ26Q27fFO1Q2:!y[/!yT'!yN'!yH+0!u+,@!y<5CfBfAO3!{e&!uz1A!vr2E!vr%!s_%DfCfB!yu%;!w&8A!w&0;!t-9!w&-;!w&3A!w&2E!w&&;!w&3!sy-B!u%2F!u%+2:O1S2<!ty8B!ty0<!ty6B!ty0<!ty3B!ty2F!ty&<!ty/!x{PFQ20fE!x{1JQ1EfIfHfGO3S2=fE!x{&JO1Q2=!x{SD!vI2H!xL/GfFfE!y,&!vN5E!vN/!sW%HfGfF!x}%>!v^6E!v^0>!v^3E!v^2I!v^&>!v^1!sw-F!tQ22=O1S2?!tI6F!tI0?!tI3F!tI2J!tI&?!tI,!x#PJQ20fI!x#1NQ1EfMfLfKO3S2@fI!x#&NO1Q2@!x#SH!wD5KfJfI!}|:I!uv/!sU%LfKfJ!ws%A!v-3I!v-2M!v-&A!v-/!t,-J!t,22@O1S2B!s}3J!s}2N!s}&B!yw,!w'NNQ20fM!w'1RQ1EfQfPfOO3S2CfM!w'&RO1Q2C!w'SL!vT5OfNfM!w'/!sR'M!uR2Q!uR%!s\%PfOfN!|X/g00hHfRfLO2g00iZQ1Xg00j`S2D!tz$!#BX+5O1Q1]g00l1S2E!s<-O2d!{y$1g00lTfSfM!w[&R!tP$fg00meg00o9S2FO2g010NS2G!s0$1eS2HfSO1!sY$g0136S2IQ!s:%g013RS2J!#B8&!#EZ$2K!#H2,!s%+!sB&LO1S2MO1S2NO1S2OO1S2PO2S2QO2!vA$Ng013oS2R!t2&!sr$;O1S2S!t_$4OS2T!~@%g014mfTfN!uE%2IQ2Tg016>S2UfT!u%&Q2IQ1fQ!s8%!#D12!t]%VO1S2WO1S2XO1S2YO1S2ZO2Q!tb,Q2R!sh/:O1S2[O2Q!tX-7OfUfO!tX18_S2\fU!tX2!s8$!tX1!#EW&2Y!vD%]!yL&!s3$^!tY5!si%2S!tQ19ofVfP!tQ-Q1ufV!tL1!s8%Q1I!s?&!t#%!xz%S!#Kp$2_!sE-I!s2&Q2JQ!xG%!x#%`O2S2a!#Hv+1;@fWfQ!tK0gfW!tK2!s8$Q1J!s?&!tK-2T!s=-I!s2&Q!t00<QfXfR!sX-g01=bS2bfX!w$2!s8$g01?3S2c!sD&!t:%L!#4;&NQ!s@%!v^$!s8'b!s8+!t4&!uA'!sl+1R!s^+!v-%\O2S2d!#9f&!sT&!t`+!ww+!t$&!ww/!uN+@DfYfS!v$/27fY!t=+!s2$!wc$iO1S2e!s\&AXfZfT!v+1BkS2ffZ!vc'!s2%!x$,1=O1S2gO2S2h!sl&D>f[fU!ud+!so'ERS2if[!so+!s2$Q!s\%!sQ2FcS2j!sQ-j!sQ3!sN&H4S2k!sN-k!sN-!t[&IFf\fV!s1$J[S2lg01K7f]fW!s9$LIS2mQ2Uf]O1Q2Z!s:$M[f^fXO2Q2mQ2\f^O1Q2^!s@$Nmf_fY!t:&TQ1If_!tI%mQ1uf`!{i%`O1O2!#Ya$g01P?f`fZ!sY,J!sF%!sY$gfa!zw%a!sY0QQfaf[!tN&b!sJ$2c!sJ%g01Rcfbf\!s1$T6S2ng01U=S2oQ2oQ2HfbO1Q2FO2Q2GO2!zv$F!s1$S2pQ2U!sE%ZO4g01UZfcf]O2Q2nQ!se+c!se02pQ2\!s:%^!sZ$Vmfdf^!uw/d!uD%!si-e!si31u!s:$1IfeO1O4!u^+X@fef_!v9/e!ss4f!ss/S2q!sv$g!s=$1Jff!sv0YSfff`!sg&!sP$2b!sg%c!sP%g01Zffgfa!sJ&Ufg!v,$Q2\!s0%!u[%\9fhfb!sJ+h!sJ%1u!s0$1Ifh!sr&]Lfifc!sN+i!sN&g!s0$1Jfi!sN&^_fjfd!sN+j!tB&b!s0%cfj!sN&`2fkfe!v{/k!v-+\fl!to$Q1u!s0$1Ifl!us0aEflff!vk/l!sc-m!sc&g!s0$1Jfm!sc0bXfmfg!sT32b!s0%c!sT%g01ckfnfh!sN%1ufn!tW%!s,$g!s,%Jfn!sR&e>fofi!uD/o!t_'1ufp!sa%pO1Q2b!s,%cfp!tc0fQfpfj!uH/p!sg+gfq!t<%q!sg%!s,$cfq!sg0gdfqfk!#5G%H!sJ%!#4d'3Q1[!#;P$rO2S2s!|_$i7frfl!sX%!#<C$r!y,%2!zP,!s8$!zP'!s\$jLfsQ1EfrfqfpO3fnfl!ux$k^fnO1g01m4S2tftQ1EfsfrfqO3S2ufofm!sM$nEfoQ2\ft!sR$oWS2vQ2Uft!uP%t!~U%20gg022GS2wQ2uO1g023aS2x!sF%O4g0252fuQ1EftfsfrO3S2yfpfn!sA$6ES2zQ1yfp!uM&uO!#>j76O1S2{O1S2|!v:%}!s,%~O2Q2Kg027NS30Q30g027mS3!#?2$32!#^C52{!sB%3O1S34O1S35O1!u-$8LS36Q1Ng029dS37Q2wQ2y!#Er%7g02;BfvQ1EfuftfsO3S38fqfoO4Q!u:%q!u:&v!u:9k!#@t+O1S39!u1$Q!tr81cO1S3:O1S3;O1S3!#SY$1Q!tm'<US3=Q2wQ38!tm->3fwQ1EfvfuftO3S3>frfp!tm+r!tm&w!tm93Q!vz%!tr/?O2Q2_Q!vx$Q32O1S3@O1S3A!sg-3!s/1ZO1S3B!so1!u-+?GS3C!u-$>!u--@ffxQ1EfwfvfuO3fsfq!y3$B8S3D!#@M+xO!#@;%1!uG&tQ2bfy!uD&5O1!ts$1!}#%y!tD-BQS3EQ2!v:$xfwfvO3S3F!tO'!}L'2D1fyQ3Fftfr!vR+tQ1u!t181I!t10EBS3Gg02FaS3HQ!t',g02H;fzQ1EfyfxfwO3S3Ifufs!t0+uQ1gfz!t07hQ1aQ3I!v_0IMS3JQ3H!s>&!t1&Jmf{Q1EfzfyfxO3S3Kfvft!vb$L>f{fv!sX$K!#Mv$2MNf|Q1Ef{fzfyO3fwfu!sQ$N_S3Lf|fw!~5$P2f}Q1Ef|f{fzO3S3Mfxfv!sO$QES3NQ1yfx!yh$oQ2Hf}!#4'&!y/+!xs+2!yV'!s%%AO1S3OO1S3PO1S3QO1S3Rg02RMS3S!ui$M!s]$5g02Sjf~Q1Ef}f|f{O3S3TfyfwO4Q!tN%y!tN,~!#5S'ZO2Q!sw$U>S3U!sw$T!sw+V\p+01@Q1Ef~f}f|O3fzfx!uL$X0S3Vfz!#6N'!sO$O!#>p0!v^$Y:p+01AQ1E!sI$f~f}O3f{fyO4Q3Vf{Q2U!sG$O1Q2Z!sX$ZNp+01B!sX&A!s]&O3f|fz!s[%|Q2!th$B!#7|$3g02[bp+01C!s[&B!s`,O3f}f{!s^%}Q1g!sM$O1Q1J!s0&!se$]6p+01D!se&C!sj,O3f~f|O4Q!|j-!sQ$!|m,3V!t7$Q2!tQ$E!|`$!s0&O3!|>%f7Q3L!s:$!tb%!#F{$N!zd%^Jg02^aS3W!s9%!yg$_AS3X!s6%f1f0!w:$_aO3S3Y!x=%!t~&f!wE,I!#4X/=O1S3ZO1S3[O1S3\O2S3]f1!x]'a8S3^Q1>Q1XQ2D!se+{Q17f2O2S3_O2O2O5!u6%i231opB1123i241r!s1$4Q1V!tZ,A!tZ0FO1Q!tB%`!tb-}O1S3a!#6'$b!tX$Q27!sU&O5!su5!sc%!u<%c!sV%1f!xj&FO1Q2~O2!s^=!#7Y'2MO1S3d!|o%S3e!uz+bS3f!sx1!#?9$!#;v%3gO2!tg?!t/&r!sS%hO1S3i!t&'b?S3j!#8:03!#Ty,!~0$!#;%%S3l!~Z&1S3mO1S3n!uKF1jO1S3oO1S3p!sa%q!v@&!#9b-3!sW-!s;-3;O1!s$9S3r!wP>4O1S3s!t6,3!t#1!s+$!uM%S3t!sw'u!s/'v!t$><O1S3w!y&&oQ1I!xR+_!xR?2XO1S3x!y26!#=J2!s%2qO1S3y!uv7z!t>?3pO1S3{!tv+!z}+!t>$6O1S3|!sf@3O1S3}!t~935O1S3!{:A<O1S40!sf639!tF@oO1S41!s^7?!s^<2S!sV7b!sV$!sS5[!wK@3Q1|O1S42!w,&43O2O5!#X9+!s$3!#fAN!t<$Q20p+01!#oM0p+01J!#7{%!yh$Hp+01GO3S44!sT&6!x2&JO1Q44!#fYJ!tV$!#71-FQ!#5U-K!#5U%!#6n%Q!#6i1!sE$!#6_/!#6Z$!#6U5D!v}$]Q!#6-0I!#4E3!sN+!#5~2I!#5~8!sV+!#5d$Q!#5_-IO1Q!#5R7!s[+!#5=$Q!#4W3!sG+!#4:%!#3S3!sG+!#3K%!~r4!sG+!~j3I!~j9!sV+x!un6!~&6!sV+!}z3!sV$|!sV=}!t-7!vv=!}Z4I!}Z9!sV+1!sV7?!sV<!}R4I!}R6!sS+[!sS6!}8E!tE-EQ!{E/J!#=t&45!zW2J!yJ4!s`$45!zW5J!zW9!sV+!zW6J!zW;!s[+!zW;!sG+!zW;!sG+!zW;!sG+!zW3J!zW9!sV+x!un6!zW6!sV+!zW3J!zW9!sV+}!t-7!vv=!zW4J!zW9!sV+1!sV7?!sV<!zW4J!zW6!sS+[!sS6!zWA!#8gRJ!#8g%I!#8g3N!#8g%Mp+01Lp+01KO3S46!sT&!#8g&NO1Q46!#8gI!uX+GQ!|?/L!|?&!|<2L!{/4H!s]0M!|v+7!|N5M!|N9!sh$47!|N8M!|N;!s[+!|N;!sG+!|N;!sG+!|N;!sG+!|N3M!|N9!sV+x!un6!|N6!sV+!|N3M!|N9!sV+}!t-7!vv=!|N4M!|N9!sV+1!sV7?!sV<!|N4M!|N6!sS+[!sS6!|NC!tC-!#uh$!z,'N!z,+8!z,5N!z,9!sh$48!z,8N!z,;!s[+!z,;!sG+!z,;!sG+!z,;!sG+!z,3N!z,9!sV+x!un6!z,6!sV+!z,3N!z,9!sV+}!t-7!vv=!z,4N!z,9!sV+1!sV7?!sV<!z,4N!z,6!sS+[!sS6!z,?!#7SRN!#7S%M!#7S3R!#7S%Qp+01Pp+01OO3S49!sT&!#7S&RO1Q49!#7SRKQ!{m/P!{m&!{j5P!{j9L!se0Q!|T+:!{|8Q!{|;!sm$4:!{|=!sG+!{|;!sG+!{|;!sG+!{|3Q!{|9!sV+!{|3Q!{|9!sV+!{|3Q!{|9!sV+}!t-7~!sV<!{|4Q!{|9!sV+1!sV7?!sV<!{|4Q!{|6!sS+[!sS6!{|A!tA-MQ!yS/R!yS+;!yS8R!yS;!sm$4;!yS=!sG+!yS;!sG+!yS;!sG+!yS3R!yS9!sV+!yS3R!yS9!sV+!yS3R!yS9!sV+}!t-7~!sV<!yS4R!yS9!sV+1!sV7?!sV<!yS4R!yS6!sS+[!sS6!yS=!#6ORR!#6O%Q!#6O3V!#6O%Up+01Tp+01SO3S4<!sT&!#6O&VO1Q4<!#6OROQ!{;/T!{;&!{88T!{8;P!sj0U!|#+=!{J=!sY$4=!{J=!sG+!{J;!sG+!{J3U!{J9!sV+!{J3U!{J9!sV+!{J3U!{J9!sV+}!t-7~!sV<!{J4U!{J9!sV+1!sV7?!sV<!{J4U!{J6!sS+[!sS6!{J?!t?-QQ!xt/V!xt+>!xt=!sY$4>!xt=!sG+!xt;!sG+!xt3V!xt9!sV+!xt3V!xt9!sV+!xt3V!xt9!sV+}!t-7~!sV<!xt4V!xt9!sV+1!sV7?!sV<!xt4V!xt6!sS+[!sS6!xt;!#5>RV!#5>%U!#5>3Z!#5>%Yp+01Xp+01WO3S4?!sT&!#5>&ZO1Q4?!#5>RSQ!z\/X!#5>'!zY;T!sV0Y!{4+@!zk=!sY$4@!zk=!sG+!zk3Y!zk9!sV+!zk3Y!zk9!sV+!zk3Y!zk9!sV+}!t-7~!sV<!zk4Y!zk9!sV+1!sV7?!sV<!zk4Y!zk6!sS+[!sS6!zk=!t=-U!xQ0Z!xQ+A!xQ=!sY$4A!xQ=!sG+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+}!t-7~!sV<!xQ4Z!xQ9!sV+1!sV7?!sV<!xQ4Z!xQ6!sS+[!sS6!xQ9!#4<RZ!#4<%Y!#4<3^!#4<%]p+01!tD$[O3S4B!sT&!#4<&^O1Q4B!#4<RW!z90\!#4<'!z6;X!sV0]!zi+C!zH=!sY$4C!zH5]!zH9!sV+!zH3]!zH9!sV+!zH3]!zH9!sV+}!t-7~!sV<!zH4]!zH9!sV+1!sV7?!sV<!zH4]!zH6!sS+[!sS6!zH;!t;-Y!x-0^!x-+D!x-=!sY$4D!x-5^!x-9!sV+!x-3^!x-9!sV+!x-3^!x-9!sV+}!t-7~!sV<!x-4^!x-9!sV+1!sV7?!sV<!x-4^!x-6!sS+[!sS6!x-7!#3NR^!#3N%]!#3N3b!#3N%ap+01`p+01_O3S4!#3b$!#3N+bO1Q4E!#3NR[!yn0`!#3N'!yk;\!sV0a!zF+F!y}5a!y}9!sh$4F!y}5a!y}9!sV+!y}3a!y}9!sV+}!t-7~!sV<!y}4a!y}9!sV+1!sV7?!sV<!y}4a!y}6!sS+[!sS6!y}9!t9-]!wc0b!wc+G!wc5b!wc9!sh$4G!wc5b!wc9!sV+!wc3b!wc9!sV+}!t-7~!sV<!wc4b!wc9!sV+1!sV7?!sV<!wc4b!wc6!sS+[!sS6!wc5!~`Sb!~`&a!~`4f!~`&ep+01dp+01cO3S4!}9%!~`,fO1Q4H!~`S_!yK0d!~`+!yH3d!yH9`!se0e!z2+I!yZ5e!yZ9!sh$4I!yZ5e!yZ9!sV+}!t-7~!sV<!yZ4e!yZ9!sV+1!sV7?!sV<!yZ4e!yZ6!sS+[!sS6!yZ7!t7-a!w10f!w1+J!w15f!w19!sh$4J!w15f!w19!sV+}!t-7~!sV<!w14f!w19!sV+1!sV7?!sV<!w14f!w16!sS+[!sS6!w13!}cSf!}c&e!}c4j!}c&ip+01hp+01gO3S4K!sT&!}c'jO1Q4K!}cSc!xq0h!}c+!xn3h!xn9d!se0i!yX+L!y$5i!y$9!sh$4L!y$5i!y$9!sV'!y$4i!y$9!sV+1!sV7?!sV<!y$4i!y$6!sS+[!sS6!y$5!t5-e!vW0j!vW+M!vW5j!vW9!sh$4M!vW5j!vW9!sV'!vW4j!vW9!sV+1!sV7?!sV<!vW4j!vW6!sS+[!sS6!vW1!|WSj!|W&i!|W4n!|W&mp+01lp+01kO3S4N!sT&!|W'nO1Q4N!|WSg!x?0l!|W+!x<3l!x<9h!se0m!x~+O!xN5m!xN9!sh$4O!xN5m!xN9!sV+1!sV7?!sV<!xN4m!xN6!sS+[!sS6!xN3!t3-i!u}0n!u}+P!u}5n!u}9!sh$4P!u}5n!u}9!sV+1!sV7?!sV<!u}4n!u}6!sS+[!sS6!u}/!{KSn!{K&m!{K322!{K%21p+0!sJ%oO3S4Q!sT&!{K&22O1Q4Q!{KSk!we/20!{K+!wb2!s@%!wb5l!se01!xL+R!wt4!sC%9!sh94R!wt4!sV%?!sV<!wt3!sV%!wt2!sS+[!sS6!wt1!t1-m!uK02!uK+S!uK52!uK9!sh$4S!uK52!uK9!sV'!uK42!uK6!sS+[!sS6!uK,!z?R22!z?%21!z?46!z?&5p+0!s8%3O3S4T!sT&!z?'6O1Q4T!z?So!w304!z?'!w044!w0820!se05!wr+U!wB55!wB8!sh%4U!wB55!wB5!sS,[!sS6!wB/!t/-1!tq06!tq+V!tq56!tq9!sh$4V!tq56!tq6!sS+[!sS6!tq'!y3S6!y3&5!y34:!y3&9p+028p+027O3S4W!sT&!y3':O1Q4W!y3R23!vY08!y3+!vV38!vV94!se09!w@+X!vh59!vh6!se$4X!vh59!vh0!t?-5!t?0:!t?+Y!t?5:!t?6!se$4Y!t?5:!t?+!x#S:!x#&9!x#4>!x#&=p+02<p+02;O3S4Z!sT&!x#'>O1Q4Z!x#S7!v#0<!x#'!u|4<!u|68!sb0=!sb+!v33=!v3+p!#4S$F!uM%!u9&O3!s=&Gp+02?!ud&>p!ui+!%Ap'L!s%'!%II$2b]S4[!s[$O1Q3|!%BR'!s;,!$~m%!%P@-!sE/2TO3S4\Q1RQ2[g02d;S4]!sC&O2S4^!#3&$L!s_5KO3!s>71T!s>92e!tk92LO1S4_!%CC&S4`!tw&V!%E,/!tc+!%E0%!t/'1O!s>&g02eZS4a!t4+!s@/g5S4bO3O2S4c!t,%4^Q1R!s|-1\!#<L&L!${4-2@!t@+!%IC'5O1!s_,O2!sU5JQ2K!sH/!%^b,g02hOS4d!tl,O1!ua'!xA&idS4e!uc4!u~+!sA+3j!xG&S4f!uH$c!sI&3Sp!zK'U!s0&!%ZY&!so$4fQ4\!u|&`!uN&3fQ2aO1S4g!t0,!%9o$!tZ-!%JT'!#9-&!u%'kCS4h!tC'1I!v#&!vS&!t-$4gg02l_S4i!t`'!t'%!s5'!t'&!sW,!uT&g02n<S4jp!~=%O2!ss$!s5'Q1SQ3yO1S4k!sd+!vg,oYS4l!vg1!va%!s;+!|&1g031;S4m!yP/32LS4np!xZ2!sG/3jS4o!{Y5@!|1:@!|1:@!|17@O1Q!|%,!$p>$!wJ/O!#ArU@!#6d%?!#6d3!%+2%2Cp+02Bp+02AO3S4p!sT&!#6d&DO1Q4p!$s5J!#4_/!uM&A!#4Z6A!#4Z@A!x2+RQ2[!|l&!%^L$!#4O5A!wD:A!wD:A!wD7A!wD0!#4D=B!#4D9BO1Q!#4?3!s;$!#4:%q!s{&!uI-B!{K+!t%+!#4I:C!#4I>B!#4I3C!#4I1B!#4I1Q!#4D'B!#4D2!~c&B!#4?<B!#4?0r!sv$q!sI&!#4?$@!#4?'@!#4?2r!w>0!t5'!~/1!sC/!xH6B!xH:B!xH7B!xH0!v^&!#5Q'B!#5Q0B!#5Q<Q!#5L$@!#5L'C!#5L2!#58%@!#5G0@!#5G<!#53%A!#5B0!zI$!#5:3!#4x%B!#556B!|]5!#50'!uu$np!y<2!sB-!#4~5C!w>:C!w>:C!w>7C!w>0S4s!#5%:!|w:C!|w:C!|w7C!|w-t!|w5C!|w1C!|w>D!|w?C!|w4D!|w2C!|w<C!|w:C!|w=C!|w1u!sv$t!sI&!|w%A!|w+A!|w3u!wj5!|w+4sQ!{o2C!{o1C!{oDA!{o+D!{o:A!{o1A!{oDB!{o1B!{o?C!{o7C!{o>C!{o+C!{o4C!{o:D!{o:D!{o:D!{o7DO!#=oB!#=mRD!#=m%C!#=m3H!#=m%Gp+02Fp+02EO3S4v!sT&!#=m&HO1Q4v!#=mJ!}T7E!}T:E!}T7E!}T+!}Q5E!}Q1E!}Q>F!}Q?E!}Q4F!}Q2E!}Q<F!}Q:F!}Q=F!}Q1w!sd0!s|+!v%5F!v%+!s=&!}}%D!}}+D!}}3w!yc0FO!#;v=F!zm:F!zm:F!zm7FO!#;v>F!#3,0F!#3,CD!#3,'G!#3,9D!#3,0D!#3,CE!#3,0E!#3,>F!#3,6F!#3,=F!#3,'F!#3,3F!#3,9G!w>:G!w>:G!w>7G!w>0S4x!#308!zu-G!zu:G!zu=G!zu1y!zu6G!zu7G!zu9E!zu+E!zu3y!uh5!#9t+x!ym3G!ym1G!ymDE!ym+H!ym:E!ym1E!ymDF!ym1F!ym?G!ym7G!ym>G!ym+G!ym4G!ym:H!ym:H!ym:H!ym7HO!#9t@!#9rRH!#9r%G!#9r3L!#9r%Kp+02Jp+02IO3S4z!sT&!#9r&LO1Q4z!#9rI!{R+I!{R:J!{R=J!{R1{!{R6J!{R7J!{R9H!{R+H!{R3{!w80J!#7I>J!xB:J!xB:J!xB7J!#7I?J!|Z1J!|ZDH!|Z+K!|Z:H!|Z1H!|ZDI!|Z1I!|Z?J!|Z7J!|Z>J!|Z+J!|Z4J!|Z:K!w>:K!w>:K!w>7K!#7I1|!|]7!za4K!za=K!za1}!za6K!za7K!za9I!za+I!za3}!uT5!#75+|!yY3K!yY1K!yYDI!yY+L!yY:I!yY1I!yYDJ!yY1J!yY?K!yY7K!yY>K!yY+K!yY4K!yY:L!yY:L!yY:L!yY7L!#75?!#73RL!#73%K!#733P!#73%!uH$Np+02MO3S4~!sT&!#73&PO1Q4~!#`nM!z{-M!{>=M!{>050!{>6M!{>7M!{>9K!{>+K!{>250!v|0M!#6y>M!x-:M!x-:M!x-7M!#6y?M!|F1M!|FDL!|F+O!|F:L!|F1L!|FDM!|F1M!|F?N!|F7N!|F>N!|F+N!|F4N!|F:O!w>:O!w>:O!w>7O!|FB!vu1M!vu+P!vu:M!vu1M!vuDN!vu1N!vu?O!vu7O!vu>O!vu+O!vu4O!vu:P!vu:P!vu:P!vu7P!vu>!#4;RP!#4;%O!#4;3T!#4;%!~'$Rp+02QO3S51!sT&!#4;&TO1Q51!#4;J!x]-O!x]+R!x]:P!x]1P!x]DQ!x]1Q!x]?R!x]7R!x]>R!x]+R!x]4R!x]:S!x]:S!x]:S!x]7S!x]@!vT4Q!vT1Q!vTDR!vT1R!vT?S!vT7S!vT>S!vT+S!vT4S!vT:T!vT:T!vT:T!vT7T!vT<!|1ST!|1&S!|14X!|1&Wp+02Vp+02UO3S52!sT&!|1'XO1Q52!#`GM!x<-S!x<1S!x<DU!x<1U!x<?V!x<7V!x<>V!x<+V!x<4V!x<:W!x<:W!x<:W!x<7W!x<>!u~9V!u~1V!u~?W!u~7W!u~>W!u~+W!u~4W!u~:X!u~:X!u~:X!u~7X!u~:!{:SX!{:&W!{:4\!{:&!t=$Zp+02YO3S53!sT&!{:'\O1Q53!{:P!wf1X!wf1X!wf?Z!wf7Z!wf>Z!wf+Z!wf4Z!wf:[!wf:[!wf:[!wf7[!wf<!uK4[!uK7[!uK>[!uK+[!uK4[!uK:\!uK:\!uK:\!uK7\!uK8!z1S\!z1&[!z14`!z1&_p+02^p+02]O3S54!sT&!z1'`O1Q54!#LeS!vv$]!w37]!w3>^!w3+^!w34^!w3:_!w3:_!w3:_!w37_!w3:!tj-_!tj+_!tj4_!tj:`!tj:`!tj:`!tj7`!tj6!xuS`!xu&_!xu4d!xu&cp+02bp+02aO3S55!sT&!xu'dO1Q55!#biJ!vR'a!vR+a!vR4b!vR:c!vR:c!vR:c!vR7c!vR0S56!vU'!$666c!$666cO!$66?c!{A+!#wG,cO!$66&56!#6}%2T!sW&d!#6x'!s5'Q4_O2O2fQ!ta6d!ta7d!taAd!ta7!tE$S57!#5e$!t64e!t67e!t6Ae!t67e!uq%!ul3f!ul1f!ul+S58!#36/!sE+!t\4f!t\3!sZ1g!sZ7g!sZ/!tb3h!tb1h!tb-9f!#Xs0h!t'&g035FS5:Q1NQ3|Q!|s&RQ2Tf0O2S5;Q1Rf0!sm&i251z!{t$5S5<g035dS5=g036DS5>O1g0370S5?Q!s3'PS5@Q1N!s3%nS5A!s3'8LS5Bg0390S5C!s;'9[S5Dg03::S5EQ5Eg03:ZS5Fg03;:S5GQ!sQ&Q5DQ!sG$Q!sB%^S5HQ1Ng03<IS5IQ1NQ2TO2S5Jg03<lS5KQ!s<%3|O2S5LO4g03=SS5MO7Q!s}9Q!sx$Q5LQ!sc+4_O2S5NO4Q5MO7O7g03>3!sb,FO2S5Og03>Uf0f2g03?GS5Pg03?aS5Qg03@AS5RO2S5SQ1MQ!s9%af0f!|d$RO3dg03A!wi$2Tf1O3O4S5Ti264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!y$,3|!xy%3|!}D'0i297__arith!sT$9!xz&iO1f0O6i2:3Xw1!xN$:f0O1!yG4!z7,!yG%!s6&Q5<Q5=!xc$Q!xk&Q!xf&Q!xa&Q5B!w,9!wD@J!wD,!tI'2S5U!wI&S5V!sfBU!sf$!wy,Q5OQ5T!vi%!v]%!vT3!t5-WQ!$,5-!va&!vV7!vO,n20010!s#$211000!s'$i2;1H!sK$;!vt%V!~d4!#3{3f!tR%X!#4R4g!sU7g!sU%YQ!~F4i!sU7jO1O2!x2&2T!x,~5KQ5J!wE&!sSH!wr'S5Z!wuG2T!{K%2T!}U&[!wk4kO1f1O6i2<2_!wL%<!ww&1f0O2!wy-12!s/&!wr,!x?9!x:/!#:{4!#=x6d!#=x9d!#=x6d!#=x/!#:v6!t17e!t1:e!t17e!t1-Q!#:N$!zP3K!~D+2K!~?~!~?+2KO2S5\!xn+]!saB\!~:T!t0%^!s4$K!~09g!~03!#=^6!w+7f!w+7f!w+/!#=s5!so7g!so7g!so+Q!#=_7!so$!#79%T!#74~!#74'TO2S5_!ws+`!saB_!#7/T!t0$aQ1RQ1T!#6}I!vj3h!vj7h!vj,!sU2i!sU7i!sU&!#BI2j!#BI0j!#8r,!sf0j!s{'!|Z&e!|Z~!|Z,eO2S5b!#6wHb!|WUe!#6t%e!w_9k!w_5!v02!vp$!v0%4_!v0_Z!uSBN!uSN5[!x>$_!uKJ!#8jB!sFy!zF3c!zF1c!zF+!sO$!$H@3!#M`+!{b'!#Qi$dO!#|w5!s;$!$H@,57!t7$!so+1\O2S5c!#550!#Su$!#M`+!t}$!#A}'!#Nx+!sU5!$H4,!sH$!tG,!ug&!#NM+!tV,e!tV&O2fN!uf6f!uf:f!uf7f!uf3X!t6,fO!$Jq1!t61g!t6:g!t67g!t63Y!t6,g!t6+!vq3i!vq?h!vq4i!vq2h!vq=i!vq1i!tQ+!#VY$!#eG%!ud-h!ud:h!ud7h!ud2!so/i!so:i!so7i!so+!v93k!v9?j!v94k!v92j!v9=k!v91k!v96!uE-k!uE:l!uE7l!uE<n!uE?m!uE4n!uE2m!uE/Ng03AlS5dQ5>g03BLS5eg03C8S5f!sD%CaS5g!s1%DJQ1N!$1&'2S5hg03DkS5i!s>$!&xM$O2O3Q!s8&!sK$jO3g03ETS5kO2!#7p&O3Q!#U^+F@S5lQ1Nf!sV$mQ!#U^+F^S5n!#;3Sg03GBS5o!vk$5O2S5pg03GeS5q!#K6+S5rg03HLS5sQ5E!#<D`p!sz+t!sVBp!#A[,\O2!s^+uO7S5vO8!#9w:i2=4__x!#T+$=!se$MQ1Nf0!xx/2T!v`%wQ1Rf!zH'S5!$OK%pB112=f0!xu&oO1f3O2!#:c$i2>3_H!#9T$>!#Lt$i2?1E!s1$?!#LyF!tQ'[!#3x0R!~q-!#4f8j!{4?i!{44j!{42i!{40!#>g4!yd+Q!y_;!xeW!#A}$[O2S5y!xp0Q5uO7Q!yi+!x@>!x8-!vX&f0!vP$f0!vH'!x$:kO1f2!x$'!ws%!wn&!#>uB!x6<!#5-2!#<q$5cO2p+02UQ1Wp+02fp+02b!#7M+?Q1Xp+02c!'QS%2K!'lm$5zO2Q1_!%-F+gO!%-F$!#bs'!sc7[!sc&{!sc&\!s`&!s[?1S!&sE$5|!sc&}!sc&U!sc+S5~!sf@3:O1S60!sf%6!um$!sWA1ZO1S62!sW&3!t?&7!t|J5O1!s`&4!s`%3vO1S65!s\>T!sW&6O2!&nv'!vq$66O2!#9+%!vl4_!s[&7!s[47!$c#+O!$,wWg!#pa%f!#pa3k!#pa%jp+02ip!~V$3S68!sT&!#pa&kO1Q68!$7&M!uT'eQ!yq4i!yq>fQ!yc1j!we9fQ!yM1!sM$S69!sP7!y7$!sA:!xy0!t:<!xf$!x^7fQ!xP1j!xP9fQ!xB1j!xB:!t'1g!v%2k!tm9g!v%2!&~~$6:!sP7!v%%!sA9!v%0!t:<!v%<g!v%2k!v%9g!v%2k!v%6!{CSk!{C&j!{C4o!{C&np+02mp+02lO3S6;!sT&!{C'oO1Q6;!{CVi!wi2m!vU9j!wi2n!wi%<!sP7!wi%!sA9!wi0n!t:;!wi<j!wi2n!wi9j!wi2n!wi8!t%1k!uX2o!uX%=!tS5k!uX&!sA9!uX0o!uX9k!uX=k!uX2o!uX9k!uX2o!uX4!zASo!zA&n!zA333!zA%32p+031p+030O3S6>!sT&!zA&33O1Q6>!zAVm!w@1!'Jk$!v85n!w=%!sM+2!sM<!wI/!sM>!wI;n!wI132!wI9n!wI1!sM%!wI2!t#1o!u823!ti9o!u82!sM=!u8;o!u823!u89o!u823!u82!yYR33!yY%32!yY47!yY&6p+035p+034O3S6?!sT&!yY'7O1Q6?!yYU31!vx25!vQ832!vx26!sM<!vx:32!vx26!vx832!vx26!vx4!s}13!tg27!tg93!tg=3!tg27!tg93!tg27!tg0!x_S7!x_&6!x_4;!x_&:p+039p+038O3S6@!sT&!x_';O1Q6@!x_V5!vO29!vO96!vO=6!vO2:!vO96!vO2:!vO2!s{17!t>=7!t>2;!t>97!t>2;!t>-!weS;!we&:!we4!%Sb%3>p+03=p+03<O3S6A!sT&!we'?O1Q6A!weV9!u~=:!u~2>!u~9:!u~2>!u~0!sy1;!sy2?!sy9;!sy2?!sy+!vwS?!vw&>!vw4!'PN%3Bp+03!vm$@O3S6B!sT&!vw'CO1Q6B!vwV=!ua2A!ua9>!ua2B!ua+p+038Q1H!$\D$!tW$1J!s0&!t}&!ui$!#uF$v!t2&O!#bb,1`!s;1!#at$f!sS,!sH1!t5$!%;N+!si%h!s~63U!s~:!sS'!sH1J!s~1!#cw$!sQ+!tE3!t3$!sf+!$kC$!sp'R!s5,!s}-!#eN,o!sG-!tR0!u=2!uU+!sJ-2I!s5,Q2g!s}/TQ1n!sO1!s5'!'hm&!sn,!s$9!zvS!%;d%3!%;d33!%;d%3Gp+03Fp+03EO3S6C!sT&!zv'HO1Q6!+-=K!yZ-C!yZ7D!yZ:D!yZ+D!yZ-G!yZ7D!yZ7D!yZ:!%9A'!sH'J!s~1!yZ-!%7B'3G!yZ7D!yZ+D!yZ1D!yZ+G!yZ9!tR4!u=2!yZ1D!yZ1D!yZ<D!yZ1D!yZ2D!yZ?!w[1E!w[:E!w[+E!w[-H!w[7E!w[7E!w[:!%6#'!sH'J!s~1!w[-!%50'3H!w[7E!w[+E!w[1E!w[+H!w[9!tR4!u=2!w[1E!w[1E!w[<E!w[1E!w[2E!w[;!~5S!%4#%3!%4#33!%4#%3Kp+03!ux$IO3S6D!sT&!~5'LO1Q6D!~5Q!xy$G!yC:H!yC+H!yC-K!yC7H!yC7H!yC:!%3p'!sH'J!s~1!yC-!%1q'3K!yC7H!yC+H!yC1H!yC+K!yC9!tR4!u=2!yC1H!yC1H!yC<H!yC1H!yC2H!yC=!wD4I!wD+I!wD-L!wD7I!wD7I!wD:!%0S'!sH'J!s~1!wD-!%/\'3L!wD7I!wD+I!wD1I!wD+L!wD9!tR4!u=2!wD1I!wD1I!wD<I!wD1I!wD2I!wD9!}_S!%-S%3!%-S33!%-S%3Op+03Np+03MO3S6!}s%!}_,PO1Q6E!$y>O!y++K!y++K!y+-N!y+7L!y+7L!y+:L!wX+L!y+-O!y+7!%+B'3O!y+7L!y++L!y+1L!y++O!y+9!tR4!u=2!y+1L!y+1L!y+<L!y+1L!y+2L!y+;!vl1M!vl7M!vl:M!u@+M!vl-P!vl7!%+9'3P!vl7M!vl+M!vl1M!vl+P!vl9!tR4!u=2!vl1M!vl1M!vl<M!vl1M!vl2M!vl7!|pS!%'0%3!%'033!%'0%!uX%Rp+03QO3S6F!sT&!|p'TO1Q6F!#;QP!v=$O!xT7P!xT:P!w$+P!xT-S!xT7P!xT+S!xT7P!xT+P!xT1P!xT+S!xT9!tR4h!u$1!xT1P!xT1P!xT<P!xT1P!xT2P!xT9!vU1Q!vU:Q!u%+Q!vU-T!vU7Q!vU+T!vU7Q!vU+Q!vU1Q!vU+T!vU9!tR4h!u$1!vU1Q!vU1Q!vU<Q!vU1Q!vU2Q!vU5!|%S!%'$%3!%'$33!%'$%3Wp+03Vp+03UO3S6G!sT&!|%'XO1Q6G!|%P!vG%S!x=:T!vi+T!x=-W!x=7T!x=+W!x=7T!x=+T!x=1T!x=+W!x=9!tR4h!s2-!x=4T!x=1T!x=<T!x=1T!x=2T!x=7!v>4U!tj+U!v>-X!v>7U!v>+X!v>7U!v>+U!v>1U!v>+X!v>9!tR4h!s2-!v>4U!v>1U!v><U!v>1U!v>2U!v>3!{SS!%'A%3!%'A33!%'A%3[p+03Zp+03YO3S6H!sT&!{S'\O1Q6H!#BHS!v<$W!vR+W!w~-Z!w~7X!w~+[!w~7X!w~+X!w~1X!w~+[!w~9X!tR+X!w~-X!w~:X!w~1X!w~<X!w~1X!w~2X!w~5!uf1Y!uf+\!uf7Y!uf+Y!uf1Y!uf+\!uf9Y!uf+Y!uf-Y!uf:Y!uf1Y!uf<Y!uf1Y!uf2Y!uf1!zdS!%'t%3!%'t33!%'t%3_p+03^p+03]O3S6!y@%!zd,`O1Q6I!zdP!wN%[!wN+^!wN7\!wN+\!wN1\!wN+_!wN9\!wN+\!wN-\!wN:\!wN1\!wN<\!wN1\!wN2\!wN3!uE1]!uE+]!uE1]!uE+`!uE9]!uE+]!uE-]!uE:]!uE1]!uE<]!uE1]!uE2]!uE/!ykS!%+j%3!%+j33!%+j%3cp+03bp+03aO3S6!x=%!yk,dO1Q6J!ykK!w,-_!w,+_!w,1_!w,+b!w,9`!w,+`!w,-`!w,:`!w,1`!w,<`!w,1`!w,2`!w,1!ta1a!ta+a!ta-a!ta:a!ta1a!ta<a!ta1a!ta2a!ta,!xfSd!xf&c!xf4h!xf&gp+03fp+03eO3S6K!sT&!xf'hO1Q6K!#CfM!vI'c!vI+c!vI-c!vI:d!vI1d!vI<d!vI1d!vI2d!vI/!t44e!t41e!t4<e!t41e!t42!%/O%!wUUh!wU&g!wU4l!wU&kp+03jp+03iO3S6L!sT&!wU'lO1Q6L!}=P!ut+g!ut1g!ut<h!ut1h!ut2h!ut'g03Hn!s>,i!sw$!$iWD!%$W@g03IUS6MQ!$ux'!$i@;2I!$KN'2KO!$i=+!tPa!$mt-gO2S6N!tVC!vZ%!sS%O!tT'O5!w1,!v8%!vr%!vh/!$`?$2hO!$_K%g03J<S6PQ2K!su&QQ!+qV%KO2S6RQ6O!s7'!s[+!s+%S6SQ5^Q2lg03JdS6T!sj%f1O3pB0000i2@2Ha!y4$@S6U!sS%!u1'!ss/!sF$VQ!tT%!tv%!+fk$6R!ye0m!y<'2T!uK0n!y5%!tk/!t;&!tc%!sL%oO1!tj,!td%!ta1J!sR0O2S6W!ts1!|u'NQ5dQ5>Q5eQ5f!s5$!$`@$OO2S6X!s:1@O2S6YQ5jO3O3Q!$`T;KHS6Z!s]$lQ1Nf2O2S6[f1!s5&3O2S6\O4S6]!$Z0C!$a$TQ!$`{%!,$&%2S6^Q6MQ!zD+S6_!$Z3+!snF3!sn+`Q6Mg03KfS6a!sG$\Q1>O3S6!$v=&O8!t$,!$\PP!$abD6MQ6`!$tK,!t6Y!}oE6^!}d'6_!t6/!u/`!v?'S6cO7O8O8!$^JBi2A4__x!#73$Ai2B4__x3!s4$B!zv,2If!~v%S6dQ2If3!}?$S6e!%F#&VQ5w!sL$f!$ky0!zA%f!sZ&!#7j'6fQ6e!}01!$_\-!s+$A!s+$Bf0Q6W!|m,!#88%oO1f5f6f7O6!$d{&C6__sat!$`1$Ci2D!s6%3!s6$Di2E!s6%4!s6$Ei2F!s6%5!s6$F!s+$;!#9V2i!#9V0iO!+|C&p+03aQ1K!#KL%m!#DP'm!$3N$k!#S2,g03LIS6g!~6$G!#4T+!sa%n!#S^0!sM&J!sM-J!sM1RQ2Tg03MaS6h!sL-!s@,OBS6i!s@1!#U7&!sX+Q!sH0I!t08PdS6j!t08RFS6k!t0:!sX'Q!sH0!u:2N!yH$;Q2If0!tM&oO!#H%/T!+hS$!vO&n!#7&$S6l!wU%6l!$\n$!yX&i2G1i!yE$G!t,6J!t,?J!t,0m!t,&m!t,0!t$-!uz,SiS6n!uX,2IQ!s5+!,'R73UKS6o!sW1o!sW@VnS6p!sW1p!sW6RQ4gg03XMS6q!sT1!s5'!%zI1!s$3!#DIR!'+#%3!'+#34!'+#%41p+04!sJ$oO3S6r!sT&!#DI%42O1Q6r!#UMO!|L/n!zs,40!|L=o!z8,41!{B0!{m&o!{=0!{x&o!|B:o!|B+o!tM-!s~3j!s~7k!s~:!sS'!sH1!t~2!|8542!|8>41!{1's!xs&s!{1;!|35!t$<J!t$0t!t$&t!|3B!{w&o!|-1o!{U8!{r&o!|%1!sR;p!sR1p!sR6RQ4g!{h&o!{w1o!{wF!yf6!z%$2!vG-!yf3!sG'!yf0!s;-!yf040!yf'!sH'I!s~7j!s~7k!s~:!sS'!sH1!t~2!yf63!yf?2!xd'u!vb&u!yfN3!yf?!t$+v!t$&v!yfH!uN&!yf'!ug$!yf;!sR-o!sR?p!sR1p!sR6!yf,!sO-!s5'!yf@!#6]Q4!'4E%4!'4E34!'4E%45p+04!s8$3O3S6w!sT&!#6]&6O1Q6w!#6]V!~c,!x/&4!{N73!{N73!{N:3!{N+3!{N-5!{N73!{N73!{N:3!{N+3!t~-5!{N?6!{N?5!zL'x!xJ&x!{NN6!{N?!t$+y!t$&y!{NI3!{N13!{N?3!{N13!{N?3!{N13!{N<3!{N13!{ND!y=14!y=74!y=:4!y=+4!y=-6!y=74!y=74!y=:4!y=+4!y=-6!y=?7!y=?6!x;'z!v9&z!y=N7!y=?!t$+{!t$&{!y=I4!y=14!y=?4!y=14!y=?4!y=14!y=<4!y=14!y=@!#5cR!'<u%4!'<u34!'<u%49p+048!v}%3S6|!sT&!#5c&:O1Q6|!$'|O!zP%6!z}77!z}:7!z}+7!z}-9!z}77!z}77!z}:7!z}+7!z}-9!z}?:!z}?9!y{'}!wy&}!z}N:!z}?!t$+~!t$&~!z}I7!z}17!z}?7!z}17!z}?7!z}17!z}<7!z}17!z}B!x~18!x~:8!x~+8!x~-:!x~78!x~78!x~:8!x~+8!x~-:!x~?;!x~?:!w|&70!uz%70!x~N;!x~?!t$+!v|&71!x~I8!x~18!x~?8!x~18!x~?8!x~18!x~<8!x~18!x~>!#4{R!'Eq%4!'Eq34!'Eq%4=p+04<!v{%3S72!sT&!#4{&>O1Q72!#4{P!zD$:!zf:;!zf+;!zf-=!zf7;!zf7;!zf:;!zf+;!zf-=!zf?>!zf?=!yd'3!yd&3!zfN>!zf?!t$+4!t$&4!zfI;!zf1;!zf?;!zf1;!zf?;!zf1;!zf<;!zf1;!zf@!xg4<!xg+<!xg->!xg7<!xg7<!xg:<!xg+<!xg->!xg??!xg?>!we'5!we&5!xgN?!xg?!t$+6!t$&6!xgI<!xg1<!xg?<!xg1<!xg?<!xg1<!xg<<!xg1<!xg<!#4MR>!#4M%=!#4M3!,J&%4Ap+04@!vy%3S77!sT&!#4M&BO1Q77!$>sR!zO%>!zO+>!zO-@!zO7?!zO7?!zO:?!zO+?!zO-A!zO?B!zO?A!yM'8!yM&8!zONB!zO?!t$+9!t$&9!zOI?!zO1?!zO??!zO1?!zO??!zO1?!zO<?!zO1?!zO>!x71@!x77@!x7:@!x7+@!x7-B!x7?C!x7?B!w5':!w5&:!x7NC!x7?!t$+;!t$&;!x7I@!x71@!x7?@!x71@!x7?@!x71@!x7<@!x71@!x7:!#3^RB!#3^%A!#3^3F!#3^%!s'$D!vw%3S7<!sT&!#3^&FO1Q7<!#A,P!yJ$B!yw7C!yw:C!yw+C!yw-E!yw?F!yw?E!xu'=!xu&=!ywNF!yw?!t$+>!t$&>!ywIC!yw1C!yw?C!yw1C!yw?C!yw1C!yw<C!yw1C!yw<!wx1D!wx:D!wx+!%$_,!vY$!wx<G!wx?F!vv'?!vv&?!wxNG!wx?!t$+@!t$&@!wxID!wx1D!wx?D!wx1D!wx?D!wx1D!wx<D!wx1D!wx8!~oS!,P:%4!,P:34!,P:%4!wr$H!vu%3S7A!sT&!~o'JO1Q7A!~oQ!y>$F!y`:G!y`+G!y`-I!y`?J!y`?I!x^'B!x^&B!y`NJ!y`?!t$+C!t$&C!y`IG!y`1G!y`?G!y`1G!y`?G!y`1G!y`<G!y`1G!y`:!wa4H!wa+!%%&,!vB$!wa<K!wa?J!v_'D!v_&D!waNK!wa?!t$+E!t$&E!waIH!wa1H!wa?H!wa1H!wa?H!wa1H!wa<H!wa1H!wa6!~AS!,Il%4!,Il34!,Il%4Mp+04L!vs%3S7F!sT&!~A'NO1Q7F!#JjS!yI$J!yI+J!yI-L!yI?N!yI?M!xG'G!xG&G!yINN!yI?!t$+H!t$&H!yIIK!yI1K!yI?K!yI1K!yI?K!yI1K!yI<K!yI1K!yI8!w19O!w1?N!v/'I!v/&I!w1NO!w1?!t$+J!t$&J!w1IL!w11L!w1?L!w11L!w1?L!w11L!w1<L!w11L!w14!}RS!,Ck%4!,Ck34!,Ck%4Qp+04P!vq%3S7K!sT&!}R'RO1Q7!$XxK!xq6Q!xq?P!wo'L!wo&L!xqNR!xq?Q!t$'M!t$&M!xqIO!xq1O!xq?O!xq1O!xq?O!xq1O!xq<O!xq1O!xq6!v,9S!v,?R!v,'N!v,&N!v,IP!v,1P!v,?P!v,1P!v,?P!v,1P!v,<P!v,1P!v,2!{vS!,=:%4!,=:34!,=:%4Up+04T!vo%3S7O!sT&!{v'VO1Q7O!{vY!wP$U!wm?T!wm'P!wm&P!wmIS!wm1S!wm?S!wm1S!wm?S!wm1S!wm<S!wm1S!wm4!u%4T!u%1T!u%?T!u%1T!u%?T!u%1T!u%<T!u%1T!u%0!ynS!,5j%4!,5j34!,5j%4Yp+04Xp+04WO3S7Q!sT&!yn'ZO1Q7Q!$d1R!vZ%V!vi1V!vi?W!vi1W!vi?W!vi1W!vi<W!vi1!-UG0!tS6X!tS1X!tS?X!tS1X!tS<X!tS1X!tS-!x<S!,,j%4!,,j34!,,j%4]p+04\p+04[O3S7R!sT&!x<'^O1Q7R!x<T!v+$Z!v;1Z!v;?[!v;1[!v;<[!v;1[!v;0!s}4\!s}1\!s}<\!s}1\!s}+!w8S!+}T%4!+}T34!+}T%4ap+04`p+04_O3S7S!sT&!w8'bO1Q7S!w8T!uV$^!ue1^!ue<_!ue1_!ue+ff!sz,1n!sQ0!s5+!$f{-!sE%!t1%!&JI/!u>$!//|/!s;+QO3!-:w+!s>%c!&Jv%O1p!#:`$!sB21PO3S7T!&aQ&PQ1N!si+f0!sa'B0125S7U!se'!-fq03!-5G'O1S7VQ1SQ3mO1S7WO3g03Z0S7XQ1NQ7!#?|$Np-0f0g03ZLS7Yg03ZiS7Z!s;$Q2lQ7YQ7Yi2H1pn0112H0003100!&@?'S7[Q7Y!sB$50003001012H!s'$i2I1e!t|$IQ1]Q7Wf0O6Q!t3$[NQ7Yf0O2S7\i2J2H!$nm$J!sT$;!vU-P!uk&e!vD&d!&Zt,?!&]A,!vb-QO3S7]!vb'QQ!vG0!-7W03tO1S7^O1S7_!vN%`!s,%aQ7WO3Q!vH&a!vH-!v0$Z!s1B!vW$!vO;b!sB2!vM'00!s?D!w%4!v|6Q7\!vj:Q!vjC!&]X9!{'2b!{'+Q1LQ7TQ7]!sI3!&\w'!{N$W!sB4!|?$!{K;b!{K/!+F0&7VQ3v!wX,V!wX;[!zp%!ve\3v!veDP!tq&!ve'e!zQ@d!~i'!zN,!uJ+a!uJ0!y|4b!t~iQ!t~C!xeIc!xB+Q2Rg03[mS7d!#6+%b!#6++!&|~'7eO2!s;&2KO2S7fO2Q1NQ2R!s[&cO1Q!sK$1Ng03\JS7gQ!sx+d!sC'2_!$|7c6M!$|7&_O2S7h!$}gE2T!sS$!$|4'3Q1!$ol'!,+C$2Q7g!tz&!&x0$!tuh!%#SC6R!tb:!w%$iO2!yd&2RQ7d!w2,f!wg,TO2S7jO2S7k!w$$S7lQ!wb'!}:'!sd%!sa%g!wP'7fO2S7mO!$sG$5!t7%g03]1S7nQ7k!xj/o!st+Q2Rf0!sb&pQ!se3Q7n!tp-!sg-q!sg/Q7n!uA,!t^$jO2!sT,!u5%7p!th5QS7rQ7og03]oS7sQ2KO1S7t!uc5n!t'-!s~1S7u!u%3r!u%-7sQ1TO1S7vO2S7w!u+,7rQ7nf0!st/tO2Q!st77q!sB$S7x!se2!t9,!uk$v!uk1tO2f0!st'g03^M!s\'w!tD4!t$$5;Q5:!'46$_0S7yg03_NS7z!t80h!t8&S7{!wV/|f!s,$}Q7zQ7t!s3%~O2Q5QQ1MQ5Qf0!s@$r!vi,i!x?080!u#%2O2O3i2K1b!u-$K!t`%Q7y!se$n!tS-!sb-1!t>$82Q!tA0!s[,!u3+i!u3'83!sf,f!}c$!u,$2O2S84!vV-!tN+zQ7{Q1ff!tF05O2S86!t?/f0Q84O2S87!tL&8!'7u$84O2!sy5!uC,!sq%8!u2383Q1ff!xD-S89!st&Q87!sw3yQ88!tx$v!sv$!v%/!t^+!u~,!sp+!sm'g03_o!#31%g03`VS8:Q7iQ1RQ2K!w$%;O2Q8:Q2If2!#3X$8<!sE&2O2!u0-!t9-jO1Q1ff!w6-S8=O2S8>!ty'=O!wG,3O2S8?O2!uC$>Q8?O2O3f0Q!%#%$K!'4S$5QQ5R!vI1!t?-l!t?%5!t?/@O2S8Af0O2S8B!t9&!w8$C!t9&AQ8C!wh4!t358AQ5RO2S8Df0O2Q8B!wI5!tV+k!tV%4!tV/EO2S8F!sj&GQ!|'-8D!sq28F!sE-!zN/P!sD%O2Q8Gg03a6S8HQ8FO1O6!tq$G!t,$Q8HQ8G!s;%!ue$!zT$Ig03aUS8JQ2Kf4!%5S-4k!tp%K!%5V14!$yH'!%4\04!&nS$!#]^+000S8L!%5Y44!$|N%!%5Y-S8M!%5\:4!%6V2!sU$NQ1!&gPW!%/[D!'3g+8O!%1eCt!%0wE8O!%0J$!&glD2If0!|T&PQ5w!#Q#'!#44$QQ8<!v}1!v'$=f0f7f3f6O3S8R!#>$$!s+$C!s+$DO3!x`&vQ!z+%SQ8JQ1TQ8EQ8KQ8LQ8MQ!vn[!vAh!%53Cg03b<S8T!wk&5UO3S8!'Cj&!sfA8U!xB$!'46&!wPK!wF1!#5p$2IQ89Q1T!{K3!wL%Q!wB;i2L1l!t$$L!#Ia$RQ2Kf3!#4g&g03b_S8V!#3_5!w{&@O2O2!#3d8!s]-f0!#4e&V!#4e3!t+/8V!#3A4VO2S8W!sf$F!s4$g03c?S8X!#3L,!sC&SO2S8Y!sK$Q8XQ8Y!sF$8Ig03c_!#3J$!ykd!y#A\!&wU08Z!yvD]Q8Z!%={$!&q}C!wb$!'^;%5^Q8;!#3~/!|y&O2!xX9!xS,i2M1sn200112M01021112L!s'$!sU$MQ86g03dGS8[!#A|/Q85!}f$82g03djS8\!#@n4f1!#7M/!%K{$!#7J1i!#7J9j!#7J4!#7G5k!#7G4!#7D;k!#7D4!xdZ!#3/,t!wsG5;Q5w!wd24!wd9S8]O4O6Q7}Q8\Q!#E~+f1Q!s@'zQ7rQ81!#EJ$1O2Q8[!s5%f1!#6@'rQ7|!sG0!s5$!sG%i2N2Hn!tl$Ni2O1!s1%OO3Q2RQ7qQ7f!|e$eOS8^Q7q!#OeG]!#O;;5^!#O;&S8_!tn%kQ8^!#M0-T!t-E`!t-=a!#PC+O6!u9$o!#MK$8^Q7oQ2KQ!tF'd!#LJ-e!u[$f2S8`!tZ/!w4%!t_EV!t_=W!ug,a!tG%lQ8`!#PS,Q!s>+g03f[Q7lQ7fg03g>S8b!zw&7!%>/%!#Qw%g03gYQ7kQ7e!~\$N!|@%!#DD$c!#8M+2Rf!xa$S8dO2S8eQ2IQ8d!s8%f!sJ,3!#=>$gO2Q7g!#ht%3S8hf!#X~-12!s-%0!|l-Ki2P1!%QY$P!tW&8cQ8e!{C-K!s+$Pf0!#OE-j!~g'TO2S8iQ6RQ5a!~T&7jO2S8j!#Bl0k!~K1T!#Be4l!~G0!sk%m!#BY0n!#W^f!%NH+2!%Ni'1O3S8o!#WvB8j!xx'i2Q!%HC$!s6%Qi2R!s6%1!s6$RO3S8!'^B$;!vG'!#HG+q!vL$W!vL'eO2S8r!vL1s!vL1!#39&!vQ3t!vQ1!sp$u!vQ1v!vQt5!vL%w!vLDr!vL'!vB%!v8%S8xO4g03h:!{d&7fQ8x!z9,1VQ8eQ8f!{O$g!#Qf$hf0!{,C!{$4f!{$5Q!wY'O5O4!}g$!#We%lf3O3Q5P!%Vh%Q!#Zi'!{W-eO2!sL$!t0%1!%XP36Y!%XE02O2!%XB@Q!%WqE!#E5?!#Ej&6`O3Q5q!%T5,!#G>B!%U%E`!srKt!%UFe!%VB-S8y!%UFH!s+$A!s+$!%U6,!#g'%f!'i0$f1O3Q6fQ8QQ!%TZ$1Rf3!#Q4$z!#Gp3!#=c'!s+$!%Tc+3!#@e&!$02%lO1!%jx$4iO1p!/2>&Fp+01J!%Ts&!#wW,h!#A`+1R!s5,!ss&!#@R%g03hfS8{!t8+1g03jKp+04m!tB$!sR$p+04j!s0$f0!sm$p+04f!zw%!t$&!'dk%!#nf$S!s84U!s8/g03kcS8|!$;5%k!sO'8|!$2O%k!sa-!$j;$!s80i!s84j!s84k!s84n!s84o!s834!sn5p!s84q!s8+OFQ1Dp+04m!#}d%!vL%f0O3p!w3$3g03m7S8}!sK$f7O2Q10g03nWS8~p+04jQ!,p7%\p+04o!#>v%jO1S90!/cX$3o_S91Q3Af8!&e{$Cg040\S92p+05!wT$!u'$!uB$nf3f1!tR$Q90Q!s]%9O2S93f2!%jHl90O2S94!#7,B!zE%90O!%ksKg042<S95!#4BZ94Q7hO3S96!%lE,~O2S97!t{+!'A,[3zO2S98Q5KQ!ur-!s^?!tU0^O2S99!#TA+!vV>L!}f$fQ90!#qB$9:!u<$!~9&3z!wG&;Q1RQ9:!t%$!#S5$!~a'!sg,g042`S9<g043@S9=Q1BQ93O2O1O2S9>!s~+!ss&>!ss+ef4g043`!yc%!z]$50O1Q2v!&{g$!s3%b!s0&O2!zA$Q2x!s7&f9p+03k!#?i%2PO2S9?!#No+2P!#Nh+Q!#^}19@!#?i/2P!#?d39A!#NX0Q!#^g19Bg0456S9C!u/&2O!/bz%!sW&!s;'!s8,SO2S9D!#FU'!sI&4!s^&S9E!#7[1-0Q1!'HD~!'HD/!#uK$!#UT'9Fg045gS9!s[8f3O6S9HO7S9I!#PkMi2S4__p!$#8$SS9J!uY&1VQ8cf!yD$K!#Q11!s+$SS9L!$3A$2I!#4w'!vW%!/lF19EQ2!+\,$!sJ+p+04NO!%h,$!#C2/!s+$CQ9?Q9@Q9AQ9BQ6QQ6SQ6UQ6VQ!xG+4!xG7!%B+$!x<56!x<+M!x<4!x?s9H!xYX!#B9'99O3S9N!#G%2!+]`$S9O!xz+PQ!xu:4O6S9QO7O7S9R!%sKH9NQ5KQ!%s$/!#A>CSi2T4__p!$9>$TS9S!vl,1Vf1!y0+f0!#5Z%!}g%S9Uf2O2O2S9V!#4\$f!yI%S9WQ2!%zA0!z$&!s+$TS9Xf!$^,&9M!'SI$!#3P%!xT'!yy+6!yy%PO4!yy;!s+$D!s+$E!#63%!#5B'g046KS9YO!%}L$eO9!#@2&7!#=C%!#@D+=!s84C!s84E!s8+OB!#>v$50Q1E!#=G$nf3O3f0O3g047ZS9Zf;!#t1%48<S9[!uh%!s;%3S9\g048_S9]!sM&O2Q9]f<!#r{%QQ!sW+=!sW&^!$?aQ54!$?a$53!$?a258!#@{$57!w%$p+055O3!sQ%5Qg049<S9_!z,%9]fBQ2T!u=$:YS9`!z-$MQ1Eg04<6S9af9g04=VS9bO2!sv$f;!#L%$QQ!sk0!#Q|'!s@1!$@u$58!wt$?3S9c!t:$@KS9dQ5EQ1EQ9ag04AhS9ef9!sM$CIS9f!t<-S9gO2Q!tj+9gO3n!$1`'0000!tA-f4!sO,!t&$!u6$DdS9h!u61!sL3Q4b!th$F@S9i!sO$g04G`S9jO2!sY%!tB1!s4>1!$CSE!$5t%f>!xm&kg04IGS9l!uB$]f?!w\$S9mQ8V!xs-M!sE&1!#kA$V!$B:,f2f1O3O1S9n!}Q%!s@,1f0!$:F$!se'!#ab%VO!/V:%S9oQ9n!sF,3!#Sd$!sF+g04Ic!tC%!#Sw8i2U1y!uS$Ui2V1x!s1$VS9p!u2&9!/U0$U!s+$VS9qf0f@Q2T!#I%%!#SW&53!#SW%S9r!#:6&f?Q9rO3S9seQ9s!sW,!#`r&54!$1P/9t!s_+AQ9tO3S9ueQ9uQ9C!#AO%8O1!,bV$!#9u%!s;'!s8,[O2S9v!#:=,!sI$:!s^&!#hx19C!tV&6!$1H'!#OE$!s;'O2Q8m!ss,!s>%8!sS&!ss5!#C:$:!#<#1!s;'!#<#2!s>$<!sS&!ss28iQ8kQ8lQ8n!#=@0!#Cz$KO2S9wQ6RQ5^!#\`&f!#Cr2x!#Cr0K!#Cr4y!#\X0!wJ$z!#8k,@S9{!tA'rO2S9|!#E=,r!#E=+s!tI3}!tI1r!tI5~!#E=0s!#E=1:!vn%Hp+05C!vn2!s;'!vn3!s>$E!vn9!#`=%\O2S:1!#oC,\!u;,d!u;2:2!#`=0\!u;4:3!u;1d!u;34Q8qQ8sQ8tQ8v!vg'`O2S:5!vg-`!tR,a!tR36!vg1`!tR57!tR1a!tR38!#Cd/!#rG,5!&vT$!#rG05!,0S'2!#qM/5!$z9%!vs05!#rG25L!#rGL5LO1O2S:9!u#1!}J,K!$B;'!}J-!$rw$8u!}J3M!#4'&::!}M6\p+05O!#FN6O!#FN9Q!y]99C!#4j+!tA,;!$?d%!si$:;O2Q9z!sw,!sW+O!#5C-!t#1g04JDS:<!uG,N!#3k%S:=!u|/:=!uu/!$AV,5P!#4q&7e!u,4:<!tQ3!vr/!uz$S:>!s~0!sA%Q!uZ+?O2S:@!s|0!yb%4]p+05R!yb1!s;%S!yb4!s>%T!ybB!sL%U!ybH!sR+O2S:A!yb1!#GT$!s%/Q!#b1+!s%7!&@N2g!s+$h!#f|&RO2S:BO3Q5jO3S:C!#g&1S:D!#g,+ZQ1N!s+6!&@G$6O2S:Ef4!#ZB&O4S:Ff:!s5,f:!sV05O2S:Gf3!sq1!sS%f:!sK&:O2S:H!sb$!sn+O4O4f1!s]82!ss@9O2S:I!ss%!s7$7O2S:J!sv$:!uN<8O2S:K!u?2!s28O4O4S:L!#OhC!#ib[!&BS$42!'{V+:M!#jae!#p/'S:N!&D+I!t]-14Q3y!{c$!#Ol&S:OO8S:P!tiD!s=9!uJio!#m,3!uGL3!/oF$!w',QO8S:RO8S:S!tiapQ5q!$;B,:T!suDB!vA;!#Tt9<O6O7S:U!t#Z!vCO!+w1$!uB+V!ta;=O6S:WO7S:X!td~!td%;!t_-Y!t_;>O6S:ZO7S:[!t_z6M!t_&2{!t_-\!t_;?O6S:]O7S:^!t_~!t_$1:!t_-_!t_;@O6S:`O7S:a!t_w!#]L$!#]R%!+\E'4!s%?!0O$-!s$/S:bO2!#k7&\O2S:cO3!s{03h!sN%dO2S:eO3S:f!yG-i!v,-g!v,;AO6S:hO7S:i!~^a_!tH-6!tH-j!s}'g04K5S:k!sk9rO6!#yf$!s$1!#ytLi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x!$<O$Yi2Z4__x7!s4$Zi2[4__x!sx%[i2\4__x!+/y$\i2]5__x1!#@]$]!s+$S!s+$Ti2^4__p!$A?$^i2_4__p!tK%_i2`4__p!tK%`i2a4__p!tK%a!#@rS1RQ2T!#=e$l!#Cx'f;O2S:m!#Bp-S:n!sB&8O2S:oQ8mQ!sH3p!#We&!#XX$:q!$J@+:O2S:rf=O2S:sQ1VQ:rf?O2S:t!s3&AO2S:u!#cI%!sW'vfCO2S:w!sJ$vfEO2S:!,^r&1fQ1fQ:b!zz$Q!zb%y!s]%zfGO2S:{!sM$!sq&|!tj&:Q2TO3S:}Q7Y!u4/!s+\!$#21!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#e@%!s+$^!s+$_!s+$`!s+$a!#l]'!#R+$VO1!0Yu2!s>,SO!0U#&!#m9,U!sE+!0\46!sC+[!sb7\!sE+!0[=6!tF/S:~!se&S;!#n_-b!sK+c!s0&O!0XL7!sM+T!$ym'!sb-!0XR6!su,1R!sg/!0XM3!sO-!u2+b!vR6!s$%Q1R!#Ja+!#Ue'!#Lk$SO!$|//!#L=$S;1O2!#M7+S!#M7&;2!#NI+S!#\<'!s5+!t2,!t[-!vq,!w_,!xM+!tB+f`f3fLfQp+01[p+02ap!$+o%50p+051p+052p+05HOJ!#kR$i2b:!$9o$622!&[H$bi2c!s:,!#5R$ci2d!s:,!#5`$di2e!s:,8!s:$ei2f!s:,!#lX$fi2g!s:+3!#{d$gi2h!s:,!$;;$hi2i!s:,!$G1$ii2j!s:,!#tQ$ji2k!s:,!#mj$ki2l!s:,!u>%li2m!s:,!u>%mi2n!s:,!u>%ni2o!s:,!u>%oi2p!s:,!u>%pi2q!s:+4!u>%qi2r!s:,!u>%ri2s!s:,!u>%si2t!s:,!u>%ti2u!s:,!u>%ui2v!s:,!u>%vi2w!s:,!u>%wi2x!s:,!u>%xi2y!s:,!u>%yi2z!s:,!u>%zi2{!s:+5!u>%{i2|!s:,!u>%|i2}!s:,!u>%}i2~!s:,!u>%~i305heq_tpB2130i319heq_lastv!s9$1!#yS%;O4!#hL%8VQ9m!$x\$!$U;+!#p$P!&;W%5!&;W35!&;W%59p+058p+057!#p$$5!#mY-!#m33;Q!#od&8f=!#od5D!#odA:O1Q9cO2Q!#oZ,Q9ef;O1Q!#oP&!t$$S;3!#oP-;!#n43!th6h!th0!#nc>!#nUD!s-$KQ!#nD'@!$E3,;4!wb$pQ9qf0fA!$Ln+!#l00!#kT&S;5!#6=&f@Q;5O3S;6eS;7Q;6!#l355!#l3/;8!sb+BQ;8O3S;9eS;:Q;9!#l6+9!#9z%S;;!#Zl&!s>'O2Q!#l-4;O!#l-6S;<!#ae+7!#^o&;=!#]t/7!ux%>!#l759!#l77S;?!#l:+;!#;7&;@!sd'!s>'!#l=7=O!#an6S;A!#l@;9wQ9xQ9yQ9{Q9|Q9}Q9~Q!#iu-D!tQ+B!t<'!s>'!#ix7F!tQ:CQ:1Q:2Q:3Q!#hg1:5Q:6Q:7Q!#gS=J!ve%D!#gV2!%Y`'2TQ!#fJ/!tB$E!#gJ5M!$Kz5;F!#gM;!'V7%!#B],@S;G!xf,L!zs+H!xf0!%W>$!#gP4N!sV+I!t|3J!#gS+P!w;+K!sg'!s>'!#gV7R!w;:L!#gY/!tJ,M!|;&!#H^%Q;M!#g\:P!#g\<S;OQ!#gZ-O!{i+P!t5&Q!t,'P!#g]:Q!#g]<S;R!#g`+!tU'S;S!w,0P!w,1!u,+R!sV&!sy3T!#g]/!#B1%U!#g`2T!yl/A!sj3V!#gT5V!yl7W!#gW;V!yl7X!#McS!#fp,!#cSD!#`tD!#^rD!#^ED!#]fD!#\JD!#[3D!#YtD!#X]D!#UxD!#UC+Q!#U>:!#azE!$qO&!#Uh2S;Y!#UkR!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#U2/!s+$^!s+$_!s+$`!s+$!#TjT:nQ:pQ:qQ:sQ:tQ:uQ:wQ:xQ:{Q!#RN,!#>6&3!#RP~!#RPzWO!#RP8W!#N|0S;Z!#RS2!sH$!#RS:WO!#RS/S;[!#RV2!sH$!#RV:!tL'S;\!sh+]!#RV2!sK$c!s0&!#RV<!,^h1!sb-!#RV:!'Vf%R!sg/!#RV7!,_0-!#?y'!vX2!s$%S;!-fY+!#P}$\O2S;_!#R\+!']k1!#79$S;`O2S;a!#86+T!#8f'b!#9K+T!#:#'c!s8-!t;,!tg-!v},!wn,!x_+!tH+faf3fLfRp!/^U%!sg$4!t$$!#R]+3p+05I!#Rb&!s+$b!s+$c!s+$d!s+$e!s+$!,E2$g!s+$!,DG$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!$ae$q!s+$r!s+$s!s+$!,Ee$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB21!#SL$!#Mn8;4!#Mn`!+HZ%5!+HZ35!+HZ%5:p!#Ms'!#Mn$6!#Mn0!#M36;!#M39<!#M3,9f>O3S;d!#M3/d!#M3B<!#M3'!sf$!sU3!#L}Jg04KYS;eg04L:S;fg04MHS;g!-tH$52g04NTS;h!yU$g04O^S;iQ1NQ5d!|R$!+fP%57O!-tc%!s>&\!s;'!s6&U!s627!s611`p!#Mu%!s6&g!sF2h!sF13U!sV2n!s62!sF23S!sF2u!t-2v!sF+=Q1NO1O3!s$;g04P;S;j!s0$QHS;kp+055p+056O2g04R[S;lO4S;mO3S;ng04SeS;oQ5Rg04U3S;pg04UeS;q!#:#'1S;rg04W3S;sg04XAS;tQ1Tg04YOS;u!0t@0!s%wRO1S;vO1S;wO1S;xO1S;yO1S;zO1S;{O1S;|O1S;}O1S;~O1S<0O1S<1O1S<2O1S<3O1S<4O1S<5O1S<6O1S<7O1S<8O1S<9O1S<:O1S<;O1S<<O1S<=O1S<>O1S<?O1S<@O1S<AO1S<BO1S<CO1S<DO1S<EO1S<FO1S<GO!%A<-<HO4S<IQ5dQ;fQ;oQ8Vg04Z]S<JQ<HQ;q!%I@$<KO4S<LQ5=Q;fO1O3S<MQ!#TW$!#Sy$;;Q;<Q;=Q;?Q;@Q!#Q?U;BQ!#PJU;DQ;EQ;FQ;GQ;HQ;JQ;KQ;LQ;NQ;OQ;QQ;RQ;SQ;TQ;UQ;VQ;WQ!#HNU1!$1&B;vO2S<NO3Q:C!$q'3S<O!$1#=:Ff;!$0o,<Pf;!s@'!$0Y:;!$/-%;O2S<QO4S<R!sj1S!$0_5!so9:IO4!sb/!$0~9;Q:!y?$Tf;Q:JO4S<U!s^$!uE6K!su0!te0V!s5/O4O4S<W!#L<~!#L<&!#I4@!$%s&!'4P$S<X!$+@0<Y!t,apQ5qQ<X!su+Z!#}UY:MQ:WO7S<!$%XZ:VQ:ZO7S<\!sg[YQ:]O7S<]!sg[\Q:`O7S<!$&2Z:_Q:hO7S<_!sg[!$#7;BO6S<!tk$a!#P=M!xiAU!$f3/!#~d4!#O{zi325__x11pB013!#@2$!#P2r1NQ!#}o-<O2S<b!#Y0%<c!s/'dQ!#}h$!sA,!%1S%S<f!#PW'2KO3S<g!s6&3f;O3S<hQ1VQ:mf?O2S<i!s3&AO2S<j!s3&CO2S<k!#Kb'!#5d$lfEO2S<mQ1VQ<lfGO2S<nQ!#}p$:y!sJ%ofIO2S<pQ!#}]$!s:$qQ2!'aS'f;!#[P0!#R/~!#R/<32p!#R5H;ZQ;[Q;]Q;^Q;_Q;aQ;bQ;cfa!#M&hQ7dQ;c!#N;$<r!#M6$f]!#M8FLS<!#Ky$!#M;~!#M;~131Q2Ig04[OS<tQ;mQ;rO2Q!s1%<HO2S<uO2eQ!#I_+!s?$IO4eQ;eQ;fQ;nQ!#Al+!#Ag~!#Ag~!#Agg<N!s/&:B!$K^$<v!#A_&<O!%3_,!#>P~!#>P+!#=kD!#=>D!#<wD!#<XD!#<9D!#;rD!#;SD!#:qO:T!#:G~!#:G0p!#:>~Q<dQ<fQ<gQ<hQ<iQ<jQ<kQ<mQ<nQ<pQ<qQ9\!#85~!#85nQ!#6H~!#6H~!#6H,!#af$<u!#6>&KO2O3!#6;3LO4eg04\YS<w!#6@$O2O6O6g04]:S<x!sS/!#Qk$<IQ<MO3O4S<yeQ<yg04^GS<z!sd$!t''3Q!#Yt$4Q!#Yo78!#Yo68O!#Yo0!s6-7!s61!#Yo$5O!#Yo0!sF-h!sF1!#Yo$!sV-n!s62!sF2!#Yo$!sF-u!t-2v!sF+!#YoBQ;jO3Q!#Ye$6p+057O2Q;lO4S<{O3!vq'L!vz,!#UI'O3S<|f0O4Q!wL+3Q<{Q<|O4S<}eQ<}Q8b!xU$!+xP%55Q5zO2S<~Q1!,EN+5!/X_'=!'an/!s[-{O2S=1!,=f'5!,&7%S=2!sS6}O2S=3!,0E'!sS%S=4O3S=5!sV561O2S=6Q!sG%7!sG63O2S=8!,']'!tL,9!sS64O2S=:Q65O3S=;!sG51^O2S=<Q1_!y<&!,1e%S==!sS6eO2S=>!%=g%!y\%9!%C8&!$rG$!sb%?!sb6mO2S=@!sb$n!t70A!sS6pO2S=B!sS$U!sS0C!sS6tO2S=D!td'u!td+v!td2EQ2lO2S=FO2S=GO2S=HO2S=IO2S=JO2S=KO2S=LO2S=MO2S=N!,S&$@Q8bQ=2Q=Np+02<!s4$5Q=Mp+028!s4$7Q=Lp+024!s4$9Q=Kp+020!s4$;Q=J!/k:$8bQ==Q=Ip+04d!s4$?Q=Hp+04`!s4$AQ=Gp+04\!s4$CQ=Fp+04X!s4$EQ2lp!&5X$]!#WB$!s$3!v6,!{5%<t!#3Y%5!#3Y/=0!#3J/9!#3J19!#3J19!#3J16!#3J19!#3J16!#3J16!#3J16!#3J16!#3J16!#3J19!#3J16!#3JR!#5`%!#3J%=OQ;uQ<>O1S=P!,Ph2!~0%<tQ!sL&?O1S=Q!sL43!sL1@O1S=RO2O1S=S!sO06Q!s728!s`1AO1S=T!t-4:!sL-q!,VB$=U!sL4<!sr1BO1S=V!sL4>!sL+g04_[S=W!sT$CO1!s-$DO1O2S=X!s^4@!t+,<G!sD4B!tJ030Q<FO1S=YO1S=Z!sT4D!sT,!tM%!#h\$!sU%[O1S=\!t]%30Q=\O1S=]!te%^!sq&2l!#wU&!s$1S=_eQ=_eg04`iS=`Q=O!{V%5dQ3WQ1Ng04b7S=aO2S=bQ!1ZG$=aQ2KQ=PO4Q5dQ!s=0[Q=Q!s=55|Q=R!s=560!s=92Q=T!s=5!$>h&=U!sB6\Q=V!s=6dQ=X!s=6lQ<G!s=6oQ=Z!s=6sQ=^O4Q5=Q=b!|A;S=cO3S=deQ=dQ8b!x%$!$2H$!#;X&!/kx'=eO2S=fQ2IQ=e!$_%D!s%~!s%O3[O1!s$OS=g!sKE!s$AS=hO1S=iO2S=jO!&Sp0!#6x$:!{K%kQ2I!s8,Q!sX%lO2S=m!s[1U!s[-n!s[$U!s[1oO2S=p!s[17!s[-q!s[$!$H\'4_O2S=rO2S=s!s[0!#87$!$Cv$=tQ2I!s8,Q1SQ=gO1S=uO2S=vO2S=w!sc1g!t@-x!sc$g!tu1yO2S=z!s[1h!t@-{!s[$!s8'Q!t8%|O2S=}!s[03U!s[-~Q2I!s8,!s[%>0O2S>!,n|$VQ;>!$'Z+!u@&14Q=!$f$$>2O2S>3O2S>4!th1!t3->!+@O+!sh$2gO2S>6O2S>7!th1S!s[-8!th$S!th19O2S>:!t81u!vW,>;!t8$u!vW0><O2S>=!s[1v!t8-!uW%v!t81?O2S>@!#A-$>AO2S>BO2S>CO2S>DO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2S>KO2Q8bQ=fQ=j!$LU27!$-q&>L!$Kq'CQ>LO3S>MeS>NQ>M!$LU58!$LU/>O!sb+EQ>OO3S>PeS>QQ>P!$LU+<O!$LU%>R!{t0!'LR$!$LU4>O!$LU7>S!$Fm+:!$0i&>T!vj'n!wG-U!$LU5<!$LU8>V!$LU+>!$3&%S>W!sd'!s>'!$LU7@O!$Fm7>X!$LU\G!tQ+Y!t<'!s>'!$LU7I!tQ:Z!$LU_M!ve%[!$LU2NO1O!%5,6!&}j%!tQ1\!$Ld5P!$Ev5>]!$Ld;PO!$Ev4>^!xu,!%1?&S>_Q!%10-!$IN0!sG$`!tm3a!$LU+S!w;+!%z0&!s>+!$LU7U!w;:cQ9CQ:?!|%&dQ:@!$L;/;!$L+7>e!$L+/R!{@+f!u0&g!sh&>f!$K%-<r!sn3h!$Km+!$ef'>i!|,0!uG%!$Km4U!sV+j!s|3k!$Kp/V!y/%l!$Kp2W!y/4!s>%X!y/7m!$L#5Y!y/7n!$L#;Y!y/7o!%^2~!%^23!$xc%!-#E'9H!%+iOg04cES>p!s7$pQ:cO3S>q!#wr'!%W~FS>r!%^A+!#t/$0!&/'%!vP&of!#D#%>!%DH0!%^W&>t!$EN1ZO!$EN8ZO!$At,S>uO2S>v!sB,p+056!%^d/!#az~!#az|!#;;$!#:]$>RQ>SQ>TQ>VQ>WQ!#7{U>YQ!#7-U>[Q>\Q>]Q>^Q>_Q>aQ>bQ>cQ>dQ>eQ>gQ>hQ>iQ>kQ>lQ>mQ>nQ!{`$!%aV~!%aVM!&H<$!%a5'Q!%`o$!|#I>q!&`1+!#Ak$w!{wP!#lR$S>x!#l1,!%`o'f0!{@$!%`a$Q2IQ>s!t3$!{}5!#jJ$S>yf0Q>u!|h%!{R,O2!{^3!%`I-!$H9~!$H9|!#^7$mQ>K!s/$kQ=l!{r~!{r~nQ>oQ9JQ!%l`6ZO!$R9=!#57&S>z!#5:%{O2S>|!sE,p+054!#5:~!#5:~!#5:~!#5:~!#5:j!%mvJ!#4l$!#3}'S>}!#4$P~!ts,9V!&kW$=iO2S?0!#3m;?1f0Q>{!#As&\!#3m,!z91!#3m~!#3m~!#3m2pQ>J!s/$nQ=o!#3m~!#3m~!#3m7U!#3P'!$_g:ZO!$_g,S?2O2S?3!sB,p+!%nh$B!#A~~!#A~~!#A~~!#A~~!#A~~!#A~X!&^U+!&0k$ZO2O3!#B9?!#4ZQ?4!#A\6!%{M%!z~'!#Ad%!#4m>5f0Q?!#Ob'U!#4m,!{<1!#4m~!#4m~!#4m2sQ>I!s/$qQ=r!{P~!{P~!{P&!{Mp5t!#R`1t!#Q{I?6!#Q{+5;f1O2!&1;8?7f!'lU$7!#6G'eO2!s5,p+050!#6:~!#6:~!#6:~!#6:~!#6:1!#67s!$WaBKQ!-uC'!#YtK!&rm$N!#YaP?8!#6%/Rf0!z=$O2!#Ck$4_!#YV7?9!zr&T!zf,!zr~!zr~!zr@!#5p%wQ>H!s/$tQ=vp+01`!#>G~!#>G~!#>G&!s%8!xt$!s%C!$J}>!&Wz$X!$K-$?:O3S?;!$el4?<!%omC:J!%oc/?=f<!$cb,<!sX7H!sI05!sd/>!$fM9<!$fM%<O2S??O4S?@f<Q:IO!%o~T<Q<QO4S?Af6Q:K!se$!t]-O4S?B!%o2~Q1NQ1}!%^D+?C!$Ju+OO8S?D!$KOB!s=:!so/RO8S?E!soDB!so;:ZO7S?F!sgD!#DkE!ug$3dO2S?GQ5p!&]a$!u}&qO2S?H!v$+I!t>`!w#%?G!su+J!uvZ:V!$fB$?K!sg[Y!$fB$?L!sg[h!s@;<`!#:H;!$f28CO6S?M!vXA?H!&G#3N!~]%!,;#'?O!&ST&!uGY!%ls;DO6S?P!t#]!%l;;EO6S?Q!t#]!$i|;FO6S?R!t#E!$iyKp!#h?,uO2S?S!#>U'S?!$Vh%S?U!$Vc&S?V!$Vn~!$Vn$i335__x12!s5$!%iA$!$V}Ai344__p7!sX$4i354__p!tY$35i364__p9!s4$6!#:vb1RQ2Tf9O2S?W!$j}+=O2S?X!#x-%?!%;u%S?ZQ:rQ8mQ!sA,[!s/'\Q!$jD$>O2S?]!#Xu%1ff;f3O2f8O3Q<bQ1VQ<bfBO2S?^!s3&DO2S?_Q1VfFQ1VfGQ1VfHQ2If<Q2aO2S?`!$>[$!#u+&!$li$?afJ!s:%?afL!$76%RQ:y!sD%b!3Dn$RQ1!sU&c!sx%=u!#C\&S?d!#zb-!s+AS?e!sG>!$Z,e3!2bb$!$Z3A!sP$4!s+$5!s+$6f0Q>vQ?3Q>|!x#$_!'}@$!#El$S?f!#]^%!$4$$ZO1!sE/!&R1$?g!#U?%!sJ+O2S?hQ!%=Z1ZO!%=Z&!sb,!%=Z5!/p\1!sb-!%=Z:!/pS%R!sg/!%=Z7!/p|-!$0~'!#zd/O!$Du&?iQ!%=Z'Y!%=Z&?jQ!$8~'WO!%=Z0W!ul%kO2S?l!$%{+W!$%{&?m!$'U+W!$'U&?n!s8-!$7M$W!$o`'YO1!tq-!w<+!#nZ-!#au+!#}#'!t\+!$=8%WO1f3fLp+01_p!1-<&Dp+02ep!$og&3p+054p+!%4;&p+05LO!&V/$!#KH~!#KH~!#KH+zQ>G!s/$xQ=y!#h%~!#h%~!#h%6!$A|$!xc$Jp!}I2oQ!$>O+!sC,S?p!sb$!s8'!#5u%q!|;%!su'p+052!#h?~!#h?~!#h?~!#h?~!#h?4!#<{V!,[+8PO2Q?:!#P\5r!#P\=!#OF$4O2S?s!%5L'!%5r,!#Nh$!%5e7I!%5e/!#P^/t!#P^'<Rf6!%5p0!#PDA<T!%6I0!tc7J!#P?$uO4!#PAB!#O=D!#Nn_WO7S?v!sgZ!#QnK2W!#Qn,w!#P4%x!tD~!tD%MO2S?y!tG+z!#N]%{!#IQZ`!#osa!td%VO2S?|!#ov1S?}!uf^?|!sm+~Q:h!#N1b<`O7S@0!#Mq\?MO7S@1!#MY\?PO7S@2!#MAM>}O8S@3!#LY%@4!$|M~!$|MQB0134!s+$5!#60\:oQ!%7a'@5Q?WQ!%7U'@6!%aC+1VfC!#uc+5f:!#<X&@7Q!&63$D!#K&+:vfF!s0+H!s0&zfJO2Q:|Q2If:!$8s0!#JI2@8!#JpFpB!$}\~!$}\&p!#JO,!#JI-?q!#Ik&g!#?E+@9Q?iQ?jQ?lQ?mQ!#F]/!#FS7!#?o+!#FSJ!t<'!#FS/!#FI+2p!#FI6M!zV$!#FI~!#FI~!#FI+}Q>F!s/${Q=|p+01X!#jk~!#jk~!#jkd!#j%E!#?u'7!#?u,4!#j+/!#j84!#ii,?@!sH/S@:!#@4E?Af<!#i=+!sJ1<Q:EO4O4S@;O4S@<!#@2~!#@2&!#g[h!#<S&1<O2S@=!#g[$!#>A+@>!t3`!#<[$@=!su+?!uLD!#g1C!#fj~!#fj3!#fOCyQ6MQ!#f<+@@!#?11!#b+&S@A!#<M~!#<M-!#a{Hp!#<S-!#acg?ZQ?\Q!#`m-3f;!#`m%!#^b~!#^b^S@B!#;B/pQ?oQ!#;3>3U!#;=qhp!#Zj50p!1m;&!#;GB!#Zj~!#Zj~!#Zj1>1Q>EQ8bQ=~Q>0p+01T!#;G~!#;G~!#;G?!$#7Y!%en%wO2S@CQ!#~~6@!&/{+!#9u~!#9u+!#6/9@?Q:Z!#Ma[?C!#Q$$@E!#:ze@=!#{L'!#:o,F!#94ZV!#ya$@G!sg[Y!%`}$@H!sgZ!#:D@!s@:PQ!#:13!u,R\Q!#x'^_Q!#whF!#R6<!#xi9GO6S@I!#<V-!#we&@J!s/'K!#<_~!#<_fi375__p!&bx$37!#3=e!#<q$!#Qm$>!#QU$<bf@O2S@!+V='ff<f4O2f!+CP%<bfC!sP+E!s0$!#vf&1VfIQ!#va-?afKO2S@M!s3&!4>U%?bfOO2Q!#v3N!#>L~!#>L\!s+$7!#>O@!'ap&!#=T$!#ke,!#>h2!sL,!#>hh!#?`'f3fLf^!#>j0!#>eB!+,m-!#>e~!#>e~8bQ>4Q>DQ8bQ;>Q>3!#rQ~!#rQ~>oQ?6Q?7f0!yg$!yH'!x@$!$KY~!$KY~!$KY~!$KY~!$KY~9HQ6c!$K/QIQ1NQ>2!'-+,!$K7G@N!$K7-!$tm$h!$K7+>2!$K77@O!$K7'!zD+O2S@P!zS1^!$K:~!$K:~!$K:2>7Q>C!s/$5Q>6!#3E~!#3E~>o!zdZ!z=@_!%,v/S@Q!zu,!$Z:CS@R!z:$RQ1Tf0!$Z13S@Sf0!#:h+!#:0$!+6_-!$Yq~!$Yq~!$Yq~!$Yq~!$Yq~!$Yq8!-Yz/@TO7S@!&Y%+@T!#5<JV!#5<4gO2O2S@WQ6d!#586X!#58+!$74+!zJ01`!#55~!#55~!#553:Q>B!s/$8Q>9!#Y6~!#Y6~!#Y69Q!#LkC!#Y&1!$Y2'!$/R%QO!+1}9S@Y!#n/7!&?c,?tf3Q<SO4S@Z!#m?3<Vf2Q!&>A%!$-D,!#lr~!#lr'!$,_x!'DU';!#>N$[!#8j1\!#[&H!#m0E[!sz+!%~zC!#m0~\Q:h!#X2^<`!#X2^?M!$QZPtO8S@^!#X++!#X6~!#X6-!#X0I!}tY@5Q!$&u$1VQ1Rf:f3O2f?O2Q:mQ!$Oc$BO2S@_!s3&D!#WZ%lfFO2S@`!s3&!$&r%<ofJO2Q<q!';D1!#W;~!#W;B!#W5H!#V{/iQ?jQ!/'y&!#Vo4!#n\R!#VhK!t='!#nR-1h!#nR5!$&n~!$&n~!$&n<!#n4~!#n4~!#n4d!#<,'?;!#;g3a!$&p=?=!&RB1!#;i5!$C87!$DW1!$C3,E!%zC%!#<0~!#<0b:!0m%BpQ5K!#n7-b!#83,!#~K+!$;p~!$;pQ!#~C$!#hYg!#7s,f?!+Hy$8O2O2!&9m%1VfE!$_{,2If;!,I?1<lfI!s0+K!#7{'M!#7{$!sW$!$_U+!#8&~!#8&np!#h9N!/=Y&!#780!#8E8!#h/i!#8E<!#h,BP!zs$!#MW~!#MW~!#MW+=Q>A!s/$;Q><!$[X~!$[X~!$[X0?g!s+$!$f+$!$aa+aO2S@!0vQ%!$es&p+053!$Z}~!$Z}~!$Z}~!$Z}~!$Z}h!$ZO?!$ZE5!%&/$S@d!#=H-!$Xl~!$Xl-!#<bD!$WQD!$VR~!$VRE1jO2S@e!$VR2@f!t'X7hQ5KQ@e!sm+g!$VR4!$Sg~!$Sg~!$Sg<!#>c'!$SO0!$S>$1RQ2_f:O2!$SE'!$RZ~!$RZj@cQ?h!$RHQ!$quT!#7V&!$RH9!$qk8!$RH~!$RH~!$RH1>@Q2l!s/$>Q>?p+01d!$RH~!$RH~!$RHo!%:iD!$PB~!$PBR?G!$<F%!%8a'@h!t$+!%/\~!%/\&p!$6u]Q!$Ij1fQ?g!~U@!$|^'!~_k!$~N&!$}V4@!$}V~!$}V~!$}VR!&QO:O!&QS&!${'%g04chS@i!&QU%6!&QU0eQ!&QU-:O!&QU0!s6-7!s61!&@2+!&QU-!sF-h!sF1!&>k+!&QU-!s6-!sF2!&=Y+!&QU-!t--!&<g'!&QUO8p+059!&QU&@jQ<>O2S@kO2Q2IQ@kQ=i!#T/&!$~c'@iQ@jQ<?O2S@!,-w%@l!sO>@O2S@!/EJ%@m!sO>AO2S@n!sO&n!1D<-!sO2BO2S@o!sO&oQ=u!sO;CO2S@p!sO&p!tI>DO2S@q!sO&q!sx>EO2S@!+Lb%@r!sO>FO2S@!/@,%@s!$17$!sO7=YO2S@!/?T%@t!/a9-!sO2[O2S@!/:?%@u!tI==\O2S@!/9f%@v!ul==]O2S@w!sO&w!sx'!&RN:O2O2S@xeQ@xeg04e2S@yQ@jQ5dQ3Wg04fAS@zQ1NO2S@{Q3XQ!s4$Q<>Q=iO4S@|Q5dQ!s@0?!s@&}!s@4@!s@&~!s@4AQ4_O4SA0!s@4BQ=uO4SA1!s@4C!st%A2!s@4D!sZ&3!s@4E!s@&4!s@4FQ>2O4SA5!s@3=YQ2gO4SA6!s@4[!st&7!s@4\!tj&8!s@4]!sZ&9Q5=Q@{O1SA:!~4=SA;O2SA<eQA<Q1]Q2leQ2leSA=g04f`SA>!#5G%7!&lQ8;!&lQ6;!#5V1;!#5V1;!#5V18!#5V1;!#5V18!#5V18!#5V18!#5V18!#5V18!#5V1;!#5V18!#5VR9p+05:!#5V&A?QA:O2SA@eQA@Q8bg04goSAA!&l>%7!va&8!va9!3AF&SAB!vd0<!vd2<!vd2<!vd29!vd2<!vd29!vd29!vd29!vd29!vd29!vd2<!vd29!vdS:p!wR$!vd'CQ3Xg04i=SAD!+h~$jISAEQ=QQ2[Q2SO3SAFQ8VO4SAGO4SAHQ1VQ!w+-!sh$Q!sc$Q!s^%90!s^&IQ5RO4SAJO4SAK!s^D2[Q90O3SAL!s^&MO4SAN!&QG$AOO2!&Pd29!%A{&APO!&P$+APO3SAQeSARQAQ!&Pd5:!&Pd/AS!sb+GQA!u-$TeSAUQAT!&Pd+>O!&Pd%A!#7<&!s>+!&Pd7@O!&Pd7AW!&Jm+!&P1&SAX!sd&!s>+!+cI7>!&Pa8AY!&Pa+!&P1&SAZ!sd'!s>'!&Pa7BO!&Jy7A[!#N4S!&Pa'!&P1&SA\!t<'!s>'!&Pa7K!tQ:]!#O%/!#Ni-!#O5;P!&P11SA^!&Pa2!-Cm'2!&Oa0!-J\%!tQ1_!&Pa5R!&JX5A`!&Pa;R!tV%!+`o2Ab!xu,!&PC'Ac!xu0!0EU$!&Ps4!&N+&!t|3d!&Pp+!&P@&SAe!sd'!s>'!wJ/;\!sj3fQ9C!&PG&SA!&Oq&;2!'u~1>j!&Pi6AhQ:<!';d'A!&Or&;c!'u]:VO!'u]<Aj!&Pn+!&P>'Ak!v@0U!v@1?m!sj3l!&P\/X!wR%m!&P\2Y!y&4!s>%Z!y&7n!&P\5[!y&7o!&P\;[!tV%p!y&3q!$Bvs!s@=PQ9HO7O7SAr!#Uh+!$8yV!+W3$!#e3'yO3SAs!#Uk&At!#ekJ!&-4$!zq$uO3Q!,&T-SAv!$ReKAw!$DO'!,KH%9Uf!x4$SAx!#Gw+!,&:$[O2SAyO2SA!{A$!s;%SO!,$k$SA{!$S97A|!,&K'!&CT'\O!&Qe-A}!s=,p!&Q`$SA~!t{$!#qK~!#qK~131!v[/Q<tQACQ=QO2SB0!vg%B1O2SB!%^U$fQB0!vh-B3O2eg04kUSB4QACQAFO2eQ5Qp-0g04l`SB5!#>E&GO3SB6g04m=SB7!#>i,g04nGSB8!sO09O4Q!sy%B9O2!'h|,101eQAHeQ8bQAKQAOQ!&tX-!&Hr'<O1!,>9$B:O!u1'!s@,!u8+!#NM%R!#@f%2SB;Q1M!#Ab$ndSB<!tv+1_QB:O1Q3AO4Q5RO3SB=O2Q!#?n$!#?8$AVQAWQAXQAYQAZQ!#<YUA\Q!#;dUA^QA_QA`QAbQAcQAdQAeQAfQAgQAhQAiQAjQAkQAlQAmQAnQAoQ!#4@]!#3]p94O3SB>!~o'B?Q!~rNB@!u<&!~`4!xi%AO2SBBQ!~N:BCQ!}s~!}s~!}s08bQB;QB=!x85!#yF$!x=,!w\?94Q5KQAu!wN&!wD;QB;!,e='BDg04odSBE!|2+B:Q3A!{y~!{y%!#lbF!{y~!{y6!,Dl,B?!zzKF!t=&9KQBB!z]7G!&Vx4\O!&Vx-A}O2!#:/4BH!wg%!s+$!{:~!{:~!#6S~!#6S~q!#s#+!&VX|!#69$B>!,Tm$BIQ!,E^T!s+$TSBJ!t~,!,E0&QBAQ2_O2!,E-@BKf0QA}Q!&Vi-!-Zg%!zM14SB!,zp$!zM~!zM~!zM$g0519g051dSBMQ3!5t0%3A!#?>%!'78%2_O2SBNg052>SBO!#ar%BMQ9<Q1Rg052c!sb+!+OV0!+RO+3AQ2_!#W{&!sv$PO<!#8#`!2KG$!-K$DBN!,ww'4SBQQ1!'HH$!#An,=!#B0'!5]w%f!s3$S!#Mw$BS!yS$RQ9<!5tt$BT!#hw$p+03lf!+R:3;!#O_&BU!#ZA,BUO3SBVeSBWQBV!#Z}5<!#Z}/BX!sb+IQBXO3SBYeSBZQBYg053ESB[!u<3@!u<+\!u<&3O2SB]O2SB^!u?$]!u?$\QBTO2SB!wL$!3x+%!sG2!-N3$O2SBag053lSBbQB^QB`!sO31!vz$012VQ2_O1SBcO2SBdO2g054USBeQB^O1QBO!x|$NQ2I!sY0!+ro$NQBeQ2I!,D$$!-W4%U!sI%SBfQB]QB]!vO&!uD%gQB_QBdg0553SBh!sk&!s%0f!t6/!s1:f!sS&!t%$g055Y!s7%g056<Q1f!t_&4O2i381mpB013!#3s$OSBi!vg$\!tf'\O2QBTQBcg056`!|1&!s%%9<!|7$!tR8@z!sg&9<f!,_#$!s>%!|=%BPO<SBjOBO<O6f2O4QBa!#`k+A!#`k&B!#V_&!s>+!#`k7C!#`k8Bl!#Zt+?!#`k&B!#`V&!s>+!#`k7A!#`k8Bn!#`k+!,AI&SBo!sd'!s>'!#`k7E!#_@8Bp!#`k\L!tQ+q!t<'!s>'!#`k7N!tQ:r!#C2S!#`k-!#_;$Bs!#`k2!,9q-;!'0P2Bt!#`\5!,9e5SBu!#`\;UO!'+64Bv!xc,!+B6'Bw!xc0TO!#`Y8V!#`Y8Bx!#`Y+X!w8+y!sd'!s>'!w8/>!,u[1SBzQ!+Wk-!t8'SB{!#5l%!&1J$TQB{!+Wk:X!sZ+}!#`}6B~Q:<Q?n!sJ%C!$ve&?n!#`}:Y!#`}=C1!#`}+!tF+C!,@A0X!vd1!tv+Z!sV+3!s|34!#a7/!#__$C5!#a72\O!#a78]O!#a74C6!#a75^!y]6C7!#a7;^!y]6C8!#6A&!#=_1!$I?%[f1!%bO,C9!#aIY!#>E?B>Q!0Tr/!sS@!0Xg$BI!#E&&7SC:!#UJB8y!szG9!2Lu+SC;!$8TH!#8r&!#=^%f0!#=V$C<f!xI%f1Q1fQC<!#Ah$C=O2O2SC>!sW%f1f2!sL%2Q9W!sA%?!wd-!$D}%f0!#>K%RO2SC@!}?&_O1fNO3SCA!#AP$!s+$!#FA~!#FAoi393Hx!#FB$!u1$!$6a'2i3:2HxpB013:!#<:$O8!$6\2!#`z%!w2%BO2QB!&<7%!#^`&Q!#^[0CBO1g057ESCCQ2oQ2S!sb$O1SCD!#^p%O2O2eQ!#a2/QAIO4!#ag%Q!#ab+JO3SCE!sQ2!#aX+!sE$F!#aX'CF!#aX5K!#aX$N!$E&%!#aX82[O2SCG!#I@$B:!#aI0!#zQ$2SCH!ug9G!#aD/CI!#aD~!#aD~!#aD~5FQ!#m@B!#4I%!&eT+!#Y7ICJ!#a3/!#lX$BA!x2&!~B4SSCK!#`~~!#`~~!#`~1CHQCI!#O}ayQ!-&z0!#O}9CH!#`~'CLQ!#`y,CG!#`y~!#`y~!#`ykA!&tGJCM!#`y+Az!zX7NQ!#`D~!#`D~!#`D~!#`D~!#`D~!#`D<As!#`D$CO!#`D\CP!#`D5Ay!#`DECQQ!#_t~!#_t~!#_t+Q!#]3;!#=c$RQ!#]%0CRQ!#\y2!#\K$BZQBYQ!#[h8!sq%S!#Y@$CT!#Zl+CS!#[^$CUO2SCV!#>j$!sG2!#[^'CWQBbQCTQC!sJ4BcO2SCXO2QBeQCT!#[D?!#Z|'BgQCUQCXQ!#Zl^BiQCSQCS!#YI%CS!#Z2&Q!#Y:/CWQBkQBlQBmQBnQBoQ!#V[UBqQ!#UfUBsQBtQBuQBvQBwQBxQByQBzQB|QB~QC0QC1QC2QC4QC5QC6QC7Q!#My;!#MdxAs!#MdSCO!#Lh,!+B3+!#Ls\!za%Z!#Ls0Z!#Ls%[!z>%\Q!#L[6Q!#L>~!#L>|p!#L75!#L1;!$-,$CB!#IH,!#I=9B1O1Q!#Ky$9!vt%O1SC]!#Ky>L!#Ky6MO3SC^!#Ky;!sE$_!#Ky+_!#Ky5Ne!$^:'g057eSC`!ss/!+#t$!sv$O2SCaQAGQ5dQCaQAJ!s/'MQ5=QCa!$If&SCbO4SCceQCcg0594SCdp,2fxQ1yg05:FSCeQ<<Q5dQ!/#d%d!+u%&=Q5QO1O3SCfO3SCgQ5=Q1AQ=!6Z-$ChQ=cQA;QCbp+059Q!$MX1!4g<&SCiQ!$MX-=O!$MX0!s6-7!s61!$MX$!$^V,g!sF2h!sF1!$MX$!sV-n!s62!sF2!$MX$!sF-u!t-2v!sF+!$MXBSCjQ;j!$MY%;p+05<O2SCkQ;lQ1~!+x8%8Q21g05;XSClQ!+qC%!+#>$!6Xd1!/Lg-a!'~U;CmO1SCnQ5dQ=aQ;u!#s_$!s4%=U!s/'P!sF-@O1SCo!s7-AO1SCp!s7-OO1SCq!s7-PO1SCr!s7-QO1SCs!t+'Q!s/'X!sI,;wO1SCt!s@'T!s@'!ug1!/Kb$!u?%uO1SCv!sW'R!s/&<K!s`'!tN-;}!uZ+;uQ;~!uh,!s]&g05<gQ40Q=WQ=ZQ;qQ3j!-f}+SCw!#`,$!sj,<2!sx/<3!s404!t-,V!s=-6!sK,sQ<GQ1T!sx+=^!sN-9!ss0:!s40;!s40<!s40!zB$=!|x%3!s$CSCx!sGCyQ5dg05>5SCzg05?ASC{!$SY%3AQCvO4Q5dQCzQ!s=%90Q3AQ;t!#zD'<GO2SC|O4Q5=QCz!~s%}O3SC~Q30Q=]O1SD!$`T&!$aS'!$aB'!$a1'!$`x'!$`g'!$`V'!$`E'!$`4'!$_{'!$_j'!$_Y'!$_H'A9Q!$_Q131Q>2O!$`x3!#|f&!sB82!s=9@!s=9A!s=9O!s=9P!s=9Q!s=9R!s=8;v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=8<0!s=9!wd9<!wd9<3!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=%!$gT>!s$cSD!}C$ADQAF!s/'I!s/'LQ5=QAD!#46$SD2O3SD3Q5=!#?n%ADO2O1SD4QD2!s<&!s%%=aQ1NO2Q@zO2Q=a!sL%5O9SD6Q<|Q5PQ3Wg05@MSD7Q5?!+S>$2SD8Q3XQ!s9,Q!sU$O4SD9!$'n$D8g05A\SD:Q1yQ!#@I%RQCgQChg05BcSD;Q1~!#@%%9=Q1NQCjO2QCbO5Q!+TO&8QD9O3dQ5!#Lr$?Q1_Q1~O1SD<O2SD=f4f3!,4?%L!,7>,Vg05D5SD!$kE&:!$gb8>!$kE6>!#?='!$ai+!#A,-!s6,!#A,$!$j,,g!sF2h!sF1!#A,$!sV-n!s62!sF2!#A,$!sF-u!t-2v!sF+!$g_N<p+05=!$g_&D?g05E@SD@QD6O1SDAf0!+HY%8Q17O1SDB!$M=&5FJSDCf0g05GWSDDg05HeQ=cg05J3O2SDEQDAO2O!-L2$SDFQ1!+S{%!/%j%DG!+T/%<f1!/9P$!#L_'4!w|%K<SDH!#Gp%9QD?QD6O4!,<B4!0if%5!0if%!s@&f0!+JU%!uK$LFSDI!uK&JO2O1g05MNSDKQD?!sb$g05N[SDL!sJ&MO!-U&$!'+T&i3;1RpB013;O!/n`-VQ!yn+;!yn9?!yn7?!yn2?!yn2?!yn2<!yn2?!yn2<!yn2<!yn2<!yn2<!yn2<!yn2?!yn2<!ynS=p!z\$!yn'NQ!ya,DBQ!x{+!xr+=!xr8Q!xm+:QDN!xm:!2^~%5:!xm:NQ!x`%QDKQDN!ss&!xN3!xI%!,CTR!0cQ%5!0cQ$SDO!,CW-!0cT%5Ap+05@!vt%3!sT%!,BC1C!,BC'@fEO3O3!/t8H!z=1=!z=9A!z=7A!z=2A!z=2A!z=2>!z=2A!z=2>!z=2>!z=2>!z=2>!z=2>!z=2A!z=2>!z=S!~2$@!z=+P!z=C?!z=%SDQ!z@<<QDP!z@:=!xu&<!xu&R!zC5P!zC/P!sv&!zC3!x>0>!x>9B!x>7B!x>2B!x>2B!x>2?!x>2B!x>2?!x>2?!x>2?!x>2?!x>2?!x>2B!x>2?!x>S!|M$A!x>+SQDAf1!x>51Xf3!#9R$T!xG&@!s5%U!#3a==QDS!xG/DO!x,+!+`^&DS!x,/S!s\&!x,1!#3BR!0c5%5!0c5$SDV!#3B-!0c8%5!s'$Dp+05C!#3B$A!#3B2G!#3B'DfIO!#3BJ!y|+@!y|9D!y|7D!y|2D!y|2D!y|2A!y|2D!y|2A!y|2A!y|2A!y|2A!y|2A!y|2D!y|2A!y|SBp!w/$!y|'WQDA!/8d$!y|46!ym%X!y|&C!s5%Y!y|>@!w7&A!w79E!w77E!w72E!w72E!w72B!w72E!w72B!w72B!w72B!w72B!w72B!w72E!w72B!w7SCp!w}$!w7'Z!#6^9A!|9&@!|9&[!}W+4!}W'Z!}W/Z!sS%!}W4!x547!w~%\!x5&D!#?kAA!x2&B!x29F!x27F!x22F!x22F!x22C!x22F!x22C!x22C!x22C!x22C!x22C!x22F!x22C!x2SDp!xx$!x2']!#6I/V!wp+5!wp']!wp/]p!vu$!wp0!#6GR!0fe%5!0fe$SD^!#6G-!0fh%5Ip+05!wl$G!#6G$E!#6G2K!#6G'HfMO!#6GK!yg19!yg%_!yg&F!s5%`!yj>D!yj&E!yj9I!yj7I!yj2I!yj2I!yj2F!yj2I!yj2F!yj2F!yj2F!yj2F!yj2F!yj2I!yj2F!yjSGp+05H!yj+a!~v:E!xh&D!xh&b!z++!+v#&Da!z+/a!sS%!z+2!wS-E!wS&F!wS9J!wS7J!wS2J!wS2J!wS2G!wS2J!wS2G!wS2G!wS2G!wS2G!wS2G!wS2J!wS2G!wSS!zF&!wS'c!~?0^!w9+9!w9'c!w9/cp!vu$!w9-!~=S!0fa%5!0fa$SDd!~=/!0fd%5Mp+05Lp+05K!~=%I!~=3O!~=+LfQO!~=L!y0'G!y0&H!y09L!y07L!y02L!y02L!y02I!y02L!y02I!y02I!y02I!y02I!y02I!y02L!y02I!y0SJp!w7$!y0'e!}]:I!x0&H!x0&f!yJ+!,#j&!vz%I!vz9M!vz7M!vz2M!vz2M!vz2J!vz2M!vz2J!vz2J!vz2J!vz2J!vz2J!vz2M!vz2J!vzSKp!&Xa$!vz&g!|c/!u8$H!|c1!}E%d!vy+=Q1_QCmO1SDhQ8~Q8~p!w%$!/Ly,5N!$j2%O1!/L5$!$Zv+!-wZ&!/L|$!sY2!$&J$!sY&CuO2SDi!tX+SDj!$3|+!tc8!x^+J!x^9N!x^7N!x^2N!x^2N!x^2K!x^2N!x^2K!x^2K!x^2K!x^2K!x^2K!x^2N!x^2K!x^SLp!yL$!x^'kQCn!x^+!sG$IQC~!x^3!|s-K!|s&J!sH$!w8+>Q!xm/J!x:0O!xm<L!xm;O!xm,!xb-!#@k$ef0O1QDjg05OdSDlQ18!/z6$8f!54i&MQ18f2O1!/4|$!$qx$Q3^!/4Z%!s/$!#Y~%!&Hq%!sI,!7S&%^f2f0O!3;O&8f3O1!/63$!$`Z%DnQDm!sB&4O1!t$$!/5W'5PB!/j\&!/5Y93<2b!#aB$<i3=2b!,aW$!$72$OSDoQ!uM4DnpB113<!s+$!$6g$OSDpf0Q1>Q1YQ1>QCm!3d^$DqQDh!$<m&m!$tp&!7UK%Dq!uU$!s1$hO2O3d!+F-%;SDr!#E7&!su,Q2E!s2%O2dO3QDhO3SDsQ5:Q1?QDh!sT$!y93M!y9&L!#7-%t!y<+@f0!y;,L!x`0Q!y;3;I!wh%u!sM4!$6B%Dv!y21012Kf1QDqf0O6!td5!2|\%5!2|\$SDw!td+?QDq!te,K!t>0P!te3::!zk4P!zk8Q8~fQQ!ts'1CQ!/['$R!tZ$f!~;$PfUQ9afSQ9hO2SDxfRQ2[QDifQQ!$T'`!'^V$!&D-&!$T';9v!$T''Dy!tAD!/Zi\5y!$K\$DzQ5KQ!/Z^`!/ZS$!uR-!sS?!t?&!/ZHP2[!$@s$D{!/ZH12[O2SD|Q1RQD{!/ZH3SD}!sj09<Q!/ZA$Di!zm%~O2SE0!sz+!so%E0!/ZD,Vg05PfSE1f!-JE/!/ZD&!s3$b!s0&O2fS!/ZA%RO1Q9hQ2t!s3$Q1E!yt+O3fRfQO4!$Gs0!$r~&T!$r~%Q!$r{-T!$r{0:~O!$o'/!&=u';0!sW&V!+Cc6!/UQQ!-gM'E!t[1V!$xj4!s>$!$u0'E!$qm2E4Q9SQ!/Pe,E3!'}O$!%2h-!0je%!s2'p+052!/PeU!w>$!/P`-10!s%$M!/Pf$Q9af0!~9%E5O1Q37f0O1O3f!&'#H1NQ8|Q1Ag05R<SE6O1!sE2g05SNSE7QE7!se<!s%%!s8+E6!s/&!/RZ&g05TnfUfTfSfR!8P0$fN!8T=$fJ!8YF$fF!8_K$fB!8f:$f>!8m#$f:f9!8p^$!8qR$!#;8%VSE8O1O2i3>:is_reqbitspB013>i3?!s:&wrap!s:$?i3@;is_self_blk!s;$@i3A6is_wa!s_%Ai3B7is_bac!sG%Bi3C7is_sane!s7$Ci3D8is_code!sZ%Di3E7is_wor!sZ%Ei3F7is_len!sH%Fi3G7is_next!s7$Gi3H7is_hav!s|%Hi3I8is_ndis!sI%Ii3J!sZ$len!s7$Ji3K!sI$cod!s[%Ki3L;is_dist!uq+Li3M:!tK%!s:+Mi3N!sO'!sd+Ni3O!sO&!s:+Oi3P8is_extr!&,&$Pi3Q9is_offse!th%Qi3R9!s_%gth!s9$Ri3S!vU$!t@'Si3T!uW$old!s7$Ti3U=is_window!wF+Ui3V9!s=+!s9$Vi3W8is_w!vL+Wi3X!s8$!vM+Xi3Y!s8$siz!s8%Yi3Z!s8$!tQ+Zi3[!tQ$ea!tQ%[i3\8is_total!s8$\i3]!x:$he!x]&]i3^7is_dma!$s[$^i3_8is_flag!s~%_i3`;!x&&dic!tq%`i3a!xr$!z+'ai3b!xr$a!x>&bi3c7is_m!w2'c!{ss9n0112G0001V113c13b13a13`13_13^13]13\13[13Z13Y13X13W13V13U13T13S13R13Q13P13O13N13M13L13K13J13I13H13G13F13E13D13C13B13A13@13?!}%$d1X!uP$d!8V_$!#4Q-=Q!#4G$=!#4GWQ!#4B5Q!#4=_=Q!#3B$!t~$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$0L$S!s+$T!s+$U!s+$V!s+$W!s+$!vp%Y!s+$Z!s+$[!s+$\!s+$!&86$^!s+$_!s+$`!s+$!}r%b!s+$!y~t:!y~~!y~F!uK$!yy6C!yy&C!yy~!yyOC!yy~!yy~!yy~!yyM;!yy~!yy^E!yy&E!yy~!yyOE!yy~!yy~!yy~!yyM<!yy~!yyP!/r4'RQ1EQDx!#Mg+0O3g05VTSE=!#VZ'SQ9afT!#Ib%>p+05QfVfBf1p+05Mf0!#X~%!#wS$O!4=W%?!#Yd$!$6z$!#bt'T!#bt%O1!#Wz&p+02ZQ1XfB!,wk$E?f:Q5zQ!0Wb$DC!s2$dQDB!4A,%9!4CN%E@!s=01SQ2VO1SEA!sE&B!sE4MO!4Bv$!s?'p!s/'mQ5=QDBO1SEC!#b5+SEDO2O2SEEO2SEFO6!u]3{!u]5!#Pr'!uU0V!uU&{O2SEGf:Q5{!uU-{Q!t7'HO2SEIO6!#XmD!%lgVIQ1NQ7WO2SE!#Y7$!s7$CuO2SEK!#VnGEK!%mR+EJ!/Fi+3dO1SELO2O3SEM!#W4'!#W2<VQ1RQ7W!tK$Q1RQCuQ1fQ7WQELO2SEN!#Vw-!sT&4a!z>$Q1RQ9!6k2$a!sT&OO2O2e!sM,1OQE>O1SEP!sU%EPQ!sJ&O<!$JQ/!#_&/fC!97H$g05WiO2SEQf!40h$SE!$?-/!sJ&Y=SESQ1OQ9afU!th$!xc$2!s[&O!,pG,1Xf0!zD&4k!#bR&7Q4kO2dO3SETO2Q1_QCwO1SEUO3Q!$OC&QDCf0!{b5!sf&90!#c:$!sF/!{c$!sF&EA!sF/ETQ!{B+!/v+%!$BZ,fE!$1%-i3e2rgpB113eO2SEVO2i3f2R!#8A$f!$N71!vd1DQEQf!#aZ$SEW!vW3Q!vR+V!vR/3!vRDO3SEXO2QEUO3SEY!vA8!~o+!~Y+EX!uk3SEZ!un0F!$3q2!uh%[!#:}%f!#|TR!3PE%5!3PE35!3PE%5Wp+05Vp+05U!#|Q$S!#|Q2Y!#6g%!#[i$f[O!$KPP!wV1FQEQf!/8L$SE]!wV=X!wV/5!wV-!w3%!vU2H!vU9^!#b,%!tP0GQEQf!-k-$SE_!s=+1!tP0E\!tI&6!xy71Q!xk+!t[1TQ1XfI!t[9`!x&S!3Lt%5!3Lt35!3Lt%5[p+05Zp+05Y!x&%W!x&3]!$%U'Zf_!x#M!vO0IQEQf8!vO&a!s=+3!wy3[!wy/8!vV74!vV;XQ1XfL!vV9b!si05!si,SEc!sl1\Q1XfM!sl5SEd!wBS!3IR%5!3IR$SEe!wE/!3IU%5_p+05^p+05!~n$f!sW%!wH2!#8u$SEg!sS$fcO3SEhO3SEi!wQI!$?z'!uo/j!uo01Xf:f1O2Q1XfP!uu7kg05ZPSEl!uzP_!uz&^!uz&m!uz$SEn!u}&c!u}&bp+05a!v7$O3SEo!sZ%!u}2d!zG+aff!zGGf9QEl!tuG!1Nf%5!1Nf%!z]';Q!9LE+Ep!x&+!1Nz%!t~&!u]$!|I%]!u$3c!x#&q!sP$feO3SErO3f;!u-9f>!t~$!tu<]!tu&\!ta&s!tx+:Q22f!6\x$SEt!tx+a!tx&!ts%!u`$!tx%\!tx3b!vz+_fd!vz$:f?!tr/!#5'&!4b{$EuQ8b!to&Ee!tU+9!~-'uO2f!4:z$SEv!{[-!{G'Eif9f!sN$7SEwg05ZjSE!st3OQEQ!sl+yQEv!1=L+!$#r$]!%`Y&Ez!vQ$!sg%!v4,P!#xt/\!#xP/a!#xt1f0O2SE{!#xv1a!$$c90125f?fife!#zV'!u/0!tF/[!sx0`!%s3&E|!tI+iO2SE}O3SE~!sR42[O2SF0!#zG1DoQ!$#/01~!#?8$F1QD<!$#/%1~!$#/1F1!$#/+<!$#/0F2!~g'!su,!$#/%1~!$#/%<O3SF!1HW$?QF1Q!$#/6_f!~N-!v/+R!$,A/^!u[0c!v/'F4!v/+lO2SF5O3SF6!sR4!v/%7O1SF8!$#44QDrQDs!tr&Dq!tr8`QF1!tz$!yq%F9!tv+S!$${-_!tI0d!yF+SF:!tu&m!$#>3d!$$z+F;!tl$SF<!to1F2QF3!$&l&<!to8a!vc%`!vc1T!yl0`!tF0e!{43n!ti4e!{1=Kf3QF1!$&b,!v1/QDqQ!u:+f0i3g3HmspB213!%=`$;QDh!1MA$!s3%<!s3,!sL%f5O6Q!-Kd%NQEu!#3Q%2wQEhO1SF=O1O1SF>O3!$qR$\7SF?!uZ%Ehf9f>O4SF!$vl%]HSFA!sa$fO1SFBQF=O2SFCg05^_SFD!v9&hQ1a!sI&EO!8wA&EhO1!#y1$[f>O5SFFO2SFG!&[-'F>!-,$$F@QFG!u#$D!tT+!tk%!6yf$!s8+SFH!s;$G!s;'O2SFIg05`1SFJ!u8,O3SFKO2SFLO2f=!t1$HQFLg05aESFMp!#7H&ZQEhQE~QF0QDiQ!s?2!u-$QE|QE}g05b^SFN!t0&f!sD'p+05X!uC&4iQF!48n$!/T>&Ez!~m'fiQEzO3SFOeSFPQFOQ!&%L4^!&%L/F!,[5'fkQFQO3SFReSFSQFR!%{^+b!}T+!--6&!s>+!%{^7!|;+!#~N0FU!%uy+`!%{^&F!%eB'!s>'O2SFW!%{a5b!%{a8FX!%{a+d!$#r&F!-,^'!s>'!%{a7fO!%z67FZ!%{a\m!tQ+[!t<'!s>'!%{a7o!tQ:\!%{a^63!ve%]!%{a16!2u#'2!%zp/65O!%u94F^!%{p466!%u95F_!%{p:66O!%u94F`!xu+6!/\,&SFa!xu/!t^%!%{p467!%{p8Fb!$->'69!wG+!&^F&!s>+!$->66;!wG:d!%|#-!tG+SFe!|G&!1&J&Fe!%|#969!|x/!t,3g!-/f-6!0J5&SFh!t5&!&^5&Fh!%|696:!%|6=F!&^5+!tU+SF!&^5/!v/&!%|636;!w&:!&^D/6<!yx%!&^D26=O!%|376>!yx7!&^D56?!yx7!&^D;6?!yx7pQBFQ!&FR56@O!,vL<6!&il&!&Yv$Fq!$3^&6@!#9S$ZO3SFr!$3a,!&Yx~!&Yx}!vb$E|O2eQ!#8s$!#8=$FTQFUQFVQFXQFYQ!#5[UF[Q!#4f1!%e]FF]QF^QF_QF`QFaQFbQFcQFdQFfQFgQFiQFjQFkQFlQFmQFnQFoQFpQBJQBKf0QFq!$8]-6!2[-%!w}14SF!vc%!w}~!w}~!w}+1fQE|!$?s+E}O2!}<%t!&^`$Fue!$>\8b!#5j'v!#5j-!#=W&!$=&3!#<6+w!}i3!10g&!%^{T!$EJ\!-8~$>qQ:eO3SFy!s=&:c!s7$!&ff%!%_GH!s`%6^Q99!s^%F!$ET&O7SFz!%_R'!t{^q!05}&wO2O3SF{!#nF+6^!&\r$F|!t{NF|Q7h!t{%!t0+6NO3SF}O!%{MOASF~!x+&!$F[+oQ2of!3%Q$!0/~$G0Q1fQ3\!s4$!-<G+9WQG0O2O2SG1!se,>s!u]$SG2Q1ff2!#OV$G3O!&d4&G3!%n%$!sQ%2gO2SG4O!%|a6ASG5f0!z>/H!s0&p!$Eh$SG!uN%!$Ek6!uE0H!#Dv%!%\B$G!8m,$SG8QE!5s%%Ft!ti$7!t^&9O2O2eO:!#5c~!#CKK!#5cXCMQCNQ!#::~!#::~!#::3F0!#::~!#::~!#::$CPQCQQ!#9j~!#9j~!#9j3F0QD~O2SG!&4b$SG;!#9]0FvQ!#8e]!#6sa!#6]15yO3SG<!#6]MG<!#6]'!#6OTG=!un&!#5k'!#5`&2[O2SG>!#5`+>!#5`$!#5U<?Q!#58CG8!|&$!s1$:Q!#4h+8bQFIQFKg05d6SG@p+!#gA/p+05]Q!#m|'p+05Wflfk!#VP&[!sQ$O1!#Y#'!&E6$!s80e!s8-!$'wA!/qeVEKQ5q!0Jn,!%iI$!9B}&GAO2SGB!wd'6!$'3<MQ1NQCuQGA!/oi,!$&|'!2'Z'9hg05eMSGC!2+I$4dQ9h!s/&1OQ9aQ8}!ug$fiO2!#lZ$GDO1SGEO1eQ!&WE&fhSGFQGEQGEO2!vI,hp!&Ik&p!5-f&!#ZI&4l!ve,!#9e~!#9e~p!&,%%!$1nZn!y4h!%m4'^!y8%G!yA'HO2SG!&Jm&!#3a+!t,8f2O6SGJO8!tdh!t^$!tW,KO2SGL!tW4HO8!$34<pB!'\8,!&10%V!{<-HO3f!:M:%!s<-KO3f!#3Y%O2pB!&1<+f!2D&,4n!#S5'SGMQ1R!s8,Q3!'wh%VQ!s@3!'Pg$O!+S+~!+S+~!+S++!ve+!~Y$h<SGN!#fx%!v<,!#b\%GO!uz+5!4?$+!w<0!sk$iYSGP!sk%!sY3!vo%!wY'eQ4mQ9h!sF&!~\$!s9$GEQ4nQGD!s7$ODg05k4SG!&3y$XfO!$=d&l!$5>+1l!#qi%BeSGRO2SGSQ!${e-\!${e/G7Q!${V-`O!${V0!s6-7!s61!${V$]O!${V0!sF-h!sF1!${V$!sV-n!s62!sF2!${V$!sF-u!t-2v!sF+!${VN^!v}%!${V$g05kRSGTQCyQGR!{+$1Q1_!#j#+]!#gv&1SGUfKQGRO1SG!&lw$?QGUO2!1Zn%?QGSQGUO3Q!wb+P!wb'o!wb-o!wb-WO2SGX!wb0]!%$I8a!%$I6a!wq2a!wq2a!wq2^!wq2a!wq2^!wq2^!wq2^!wq2^!wq2^!wq2a!wq2^!wqS_p!x_$!wq%Q!wl&W!wl+g05l\SGYQ40Q1f!tc-Cw!sJ%SGZfLQGWO1SG[!wy'Z!wy/XQGZO3Q8b!5fk$5bf;O2SG\!~R$!$2S,;!/>L$G]Q1!/>L&!&#W$3SG^!sP3eO2SG!#y6&!w1%bO!+vb&!2RC$!s_$`!s_3mO2SGa!z>0_!z>+O3SGb!sX3pO2SGcQ!$Jn$!uw%!6Wo%!uu$dO3SGe!sX0tO2SGf!tk'u!tk+v!tk2gO2SGhO2SGiO2SGjO2SGk!#5/%!#we$1EQ!$-Y%Q8{!sd'3O1!2FB%SGl!tG,<!$3B,G!%&a%SGn!#vp$!tm-5zO2SGoQ!$M7-b!$M7,!uv25{O2SGpQ!$K/'!:Ys%SGq!sP3}O2SGrQ!/EB'!sP$SGsO3SGt!sS261O2SGuQ!sD%v!sD33O2SGwQ!/E<'!tC+x!sP34O2SGy!/E9$Gz!sD36O2SG{!5A\'!u_$!5B'$SG|!sP07O2SG}!sP27!sP%~O2SH0O2SH1O2SH2O2SH3O2SH4O2!$N^'fQ!vy%H5!s6$M!$Q=4c!#XZ&H6!$Ni+SH7!$OI/^!$R$$H7p+02iQH5fIQ5zQEEO2SH8O6QGof2Q5zQ8WO2SH9!#~8$GqQH4!tY0{O2SH:!tY3\!tV&!tN/;!tN3{O2QH;p+02eQH:fIQ5{QEHO2SH<O6QGpf2Q5{!tN&=!tN&tQH3!tN0}O2SH>!tN3U!tN6?!tN3}O2QH?p+02aQH>fIQ5}!$Qp,}!$Qp%O2SH@O6QGrf2Q5}!t^&A!t^&vQH!wa0!z-$HBQ!t<461!t<+]QHBfIQ61!t<,61!t<-CO6QGuf2Q61!t<&D!t<&xQH1!t<0!y4$E!ut37!ut6F!t^33O2QHFp+02YQHEfIQ63!t^-3!t^-GO6QGwf2Q63!t^&H!t^&zQH0!t^04O2SHI!t^/6!$,r'SHJ!tR34O2QHJp+02UQHIfIQ64!tR-4!tR-KO6QGyf2Q64!tR&L!tR&|QG~!tR06O2SHM!v20!|{'c!}M+!ta'N!ta36O2QHNp+02QQHMfIQ66!ta-6!ta-OO6QG{f2Q66!ta&P!$Y=,fQ!~J%HQ!tX=7!tX/R!tX37O2QHRp+02PQHQfIQ67!tX-7!tX-SO6QG}f2Q67!tX&TO6!'zz1G\e!vM$kQGn!s/$^QGj!t|/1^O2SHU!yb2!#;g$`!yb1V!ty21^O2QHVp+05MQHUfIQ1^!ty,1^!ty-WO6QG]f2Q1^!ty&X!x6&`QGi!t^0eO2SHY!t^3!#<u&c!#<u'!#I;$HZ!tp/[!tp3eO2QH[p+05IQHYfIQ!#U,$!tp&e!tp-\O6QG_f2Q1e!tp&]!tp&bQGh!tp0mO2SH^!tp2!#>-'`!#EF+H_!$6_'1QGaf2Q1m!t'&`!t'&eQGg!t'0pO2SHa!t'2!#>Y'`!#>Y+Hb!un,c!si'_Q!#B'1_!#B'%SHdO2SHeO1Q!sT&NQH!#C`$!|B%_f0O1Q!s{+5!#BK&dO2QHeg05mjSHfQHd!&]m[@!0Q+C!+~D-!$aD[3j!/CM$HgO2Q!'[t/!$aR$!#qe$Hh!#arGHhQ6MQ!-<#+7!+3-ISSHi!vG&@!6^p$T!#pp$VQ1RQHg!#as$!w_%!:??%Hj!'|R%!#w/-!#aq,SSHkf!+yT0!4j=%!s2'p!8[e%5U!%50&O2O6QHaf0O6QGcf2Q1p!z>&l!#4b01tO2SHm!}+6u!}++v!tA+!}%/n!}%3tO2QH!{p$@QHmfIQ1t!}%-t!}%-oO6QGff2Q1t!td&p!#4n+QGlf!1$j$<!&T2&!#IK1!#IA&!#F:,1!#E80!#I97!sU0!#Ei1!#I1$1n!sy>c!sH$U!sH5!sE%!#Hf6!t@5!ux%O2QGnO!$fg&!uT;1aQErO1SHq!uUI!sN$!uN;!sk6!uG'!sA,!u@>!t',!u9+1!#Jo,ErO!#J[&Q!#JC&!uW%!$AE$bQErf;O3ei3h4G18'pB213hi3i4G22!s4%i!xn&8bQFCQFF!#J~%E6g05o<SHr!#L$%GD!z/$fcO3O1SHsO1QHrQFBO1SHt!uX,!$x|$g060^SHuQ!sN%u!sN&vO3SH!7ls%g062BSHxQ4]!sD&yQ4]!sW$O2QHxQHyQHyO2SHzO3SH{!#g/$E6QHt!#Ls$HwQH{Q5P!$z@'Hv!#gS'HzO2!&Yz$62_SH|!|Y$!#YV,!s06p!$Cv$!$D<&!sZMp!$DW-64:SH}!sa2!sH$O3!#{P~!#{P~Fp!#9wB!#8t?!-e0$!6@H+!#7s>SH!$&%$Rf0f!#eK&=SI0f0!vl%6=O1O!0{|$!#dd~!#dd~131SI1!#x85!$;b8!$';$!$;b1Fw!-FT&!sJ+p+05>O3SI!#gz-!#uC0!z=%!%JH:!yS/!$J-'!2uG'!$@0,!$I,%!'@~4f!$@07!$5E+hO!%L{5!26/$!$5B4j!$5B&I!%KF1!$9Y'!v%%I!%KC5!4rY%!s2'p+05D!%KC/!%K7/!s+$Fi3j!2C_$!zT$3ji3k!s6%!z^$3ki3l!s6%8!s6$li3m!s6%!&iE$!y\$31QFueg065TSI!&i=$R!$2%$!$/e,!:]j+I5!$/b-!sH+!#84$L!se'!#h2'!$060!s>,2^O2SI6O2O2SI7!s`-U!s`:!s>+2ZO2SI!+qq$1!&v@&!#hc+!#4n'O2SI9!sl/I9!#?:%I:O2g065nSI;QI7QI!$1e&!yd8`!yd'FW!yU6b!yU9!#4%A!#F6VpQ5KQ!'n/'!sSA!'_C$9!6f:D!#4o%I<Q1!&rC%f0QC<!vR%C=Q9!2`c&!sL$=!$6S'e!#5$1!zZ431QI7eO3O3O=Q!#3@7!$3n$!~X>!%UtCd!}Q7d!}Q:!$TM&SI>!wr2CPQCQ!}Q,>!}Q5f!}Q-f!}Q%@!%UnIG;eQ!|d+I5!$'9-!|JD!sR-!|8'?!|87!sN/!{~/I9!sA0!{e+@O2QI;QI?QI@!zh|!+&P'!sSA!',g$!zhNA!zh0Z!zh&[!zh2B!zh+a!zh,QI?!zP&!#Dl%Ewe!#Jh&i3n4Hfr!%%4$ni3o4G26'!s4$of1f!6Uq$1100!32Z$!s/$!$Pa%;i3p4Hms!sb%p!sTC!sL$f!sL712V!sL$212Ii3q3HM!|'$3qi3r2!s2&r!s+$!$e&%i3s4__rc!s:$!%RN$gi3t4Hinv!s4$t!t5'1!u1<u3Hfr!sS$u!sSEv3H!;AN$3v!sSC!s+$2!u]Ew4Hsok!u8$wi3x3Hfb!s3$xi3y3Hv!s3%yi3z5Hpin!$gy$zi3{4Hsc!#@$${i3|3Hs!u|%|Q9]!19O+O2!$hB,9]f@Q2TO2SIC!s=,i3}2T!x%%}f0O1Q3DQ9kO1Q9Z!2%w%!206+!s6$3Q9mO2QICQ!20Q-A!-`U%!$~<P8!$wR%7!$l3$!$~9,<!$w;%;p!+F\&!8bV$57Q!2-#>=!1?L':f?O3O!1?L2F!'k{,!0q?6<O!0q?8=O!0q?+!t$$SIDO!0q?,ID!0q?B=Q4bO2Q!2/>$:Q9jO2!tp%!2/'iB!$Y`$IE!1?`+C!uc,SIF!1?`-!1BK'!+kn~!+kn~!+kn6!y~'!s%:!/&n5!0iY'!2[P?!13W~!13W+5r!sjD!$>I8:TO6!sa+!10X&!+kn|!+kbC!w^S!10Z$!{'%2!-l{,!31<$!$?_+Q?]Q!,JF$@O2Q!,JS$<lfDO2Q!,JI%ofH!,9B$!sf%;!{e+!117k!s+%!$E>'!s+$!11=t!,JK1!+zSI!#>,$!+nhCfd!1Wl$fU!+zE5!+nU3K!yK$!#Td~!#Td~!1+29IFO3!0]U&!0MU&5Q@jO3SIG!0xq$Q;pQ;rQ<HO4SIHQ!0y3,Q!0y-+TO1O4SI!0J`,SIJ!#6P~!#6P~!#6PU!#6S4@CQ!0^4+!#6H'SIK!#6K'!0uf~!0ufI!0uV%!6~&'IL!#6xY<YO6SI!1~8C!0_O~!0_O~!0_Oc!#b@F!1DB'8!s$9!#:ez!0_{~Q<fQ:}Q9\!#:Z+!#:0$4f<O3Q@LQ?^Q?_Q!-6/$!-as%?a!,^#&?bfJO2Q?cQ1Rf<!#CJ+!#:`~!#:`N!,6MH!#:f<fd!#:hhQ7d!'{1'IN!#:t&f`!#:vF!,]j~!,]j~!,]j+1RQ<tQ@j!0q]$IO!s4&;r!#sQ$!#:w/QIH!0qh+IGQ!#:Q+!#:L~!#:L~!#:LX!#9~q!s_;Q!#5zC!29i,t!#5<$!#;8b!#:cD!#:G~!#:G~!#:G~!#:G&r!#9u:!#9w~!#9w}:rQ8uQ6f!#8E-Q?WQ!/At'IP!#M;'!#V5$Q!s6&<!#N30SIR!s?&5f!6|7%?XfAO2SIS!s3&!-JH%?XfEO2SITQ!/An'=O2SIUfG!sG%IUfIO2SI!+$8&:y!sG%W!,aB$RQ1!sX&X!t@&=!ti$!#;<m!#;B~!#;B~!#;B6INf3f4!#;9NN!zv$!#;9~!#;9~1!0v^'!#;1+!#NA%!0vc0!#;6$IO4eQ!0v^$IG!0v^$!0r3+5!,5J%;fQIHQIJO3O4SIYeQIYQ!0vT16QA?O!0s;&II!s\,!0s;-IZ!0s;06QA?QIZO4SI[eQI[Q!0s;18!$Ps$I\Q1_QAB!$310!sI+{O2SI]Q!$OX'!;xO%SI^!sS6}O2SI_Q!$N]'!sS$SI`O3SIa!sV561O2SIbQ!sG%c!sG63O2SIdQ!$L`'!tL+e!sS64O2SIf!$Tn$Ig!sG51^O2SIhQ!$Fr'!0sw&Ii!sS6eO2SIj!$6t/<!#zw'!<${'SIk!sb6mO2SIl!$7-$!t70m!sS6pO2SIn!$7@$!sS0o!sS6tO2SIp!$7U/<!$=G'!td-q!,-X$IrO2SIsO2SI!s`$uO2SIvO2SIwO2SIxO2SIyO2SIz!0s%$CQ8bQI^QIzp+02?!s4$aQIyp+02;!s4$cQIxp+027!s4$eQIwp+023!s4$gQIvp+01o!s4$iQIup+04g!s4$kQItp+04c!s4$mQIsp+04_!s4$oQIrp+04!za$!u1$p!4>u$!0s%C!z{%!+s;%!0oo3!zv%B!0{D1!z_%!sZ&!0oW$I{!sG0bQ!s72d!sX-!0oO3If!sD-!0oG3!z-%!sD&!0o?3!yw%!sD&!0n}3!yY%!sD%!0n}4!yJ%!sb&!0nm3!y;%!sD&!0n@CI|eQI|eQ=`QAC!z%%=cO3SI}eQI!1#U$!$pe&CiO2SI~Q2IQCi!07{$J!3\@%!sJ+!#31$=O1O2SJ1Q2I!s8,!sX&2O2SJ3!s[1U!s[-4!s[$U!s[15O2SJ6!s[17!s[-7!s[$!s8'!0g@$J8O2SJ9!s[0!~\%!0^a$J:Q2I!s8,!/^|$J;O2SJ<!s[1g!t8-=!s[$g!tm1>O2SJ?!s[1h!t8-@!s[$h!t81AO2SJB!s[0!'nI'O2SJCQ!0g8'!s[,DO2SJE!s[&>UQ!/U8':!'c+$2SJFO2SJ!4M?01!s~/H!s[$!s~+2gO2SJIO2SJJ!t[1S!s[-KQ!0g''!t[,LO2SJM!t81u!vJ-!+#y$u!vJ1OO2SJP!s[1v!t8-Q!s[$v!t81RO2SJS!#50$JTO2SJUO2SJVO2SJWO2SJXO2SJYO2SJZO2SJ[O2SJ\O2SJ]O2SJ^!$CB$I~QJ0Q!%^D'!vW,7eO2SJ_O!%^<&FQJ_O3SJ`eSJaQJ`Q!%^x4;!%T~-SJb!sb+HQJbO3SJceSJdQJc!%^x+?O!%^x%Je!{_0!+Z]$!%^x4!+\0&!#Yp0SJf!$52+=!%V%&J!,5n&!s>+!+[X7?O!%^u7Jh!%^u+A!$0v&J!%Vt&!s>+!%^u7!+\0&!sy3j!%^u\J!tQ+!+^y'!s>'!%^u7L!tQ:l!+[X_P!zN%m!+[X2!6Yy'2TQA!2vf2Jn!+[X5S!%Wl5J!%Wl0;!#_F-!sF$p!xT,!2/i&SJq!xT0!2p:$!$:r4T!%ZS8JrQE2QE4Q9CQ;b!zw&s!tO'b!%]P1!+Zs%!sj3t!0f%/U!z>+u!tp&!{+'Ju!ti/IN!sn3w!+Z:+!+\6'Jx!uU0V!uU1B}!sj3y!+Z$/Y!wv%z!+Z$2Z!wv/p!sj3{!+Yq5\!wv7|!+Yq;!6Jt%!x,1}Q>rQ!0b;3]O!0b;8]O!%\\-J~O2SK0!sB,p!$,U%B!#MW~!#MW~!#MW%!#6K$!#5m$JeQJfQJgQJhQJiQ!#36UJkQ!~AVJmQJnQJoQJpQJqQ!{{+JsQJtQJvQJwQJxQJyQJzQJ{QJ|QJ}Q>xQ>yf0QJ~Q!0^K-!6N_%!wn1!0Cm~!0Cm~!0Cm1J3QJ^!s/$1QJ2!x&~!x&~!x&$!0^K9!}&$!0^K:!}G'SK!/r%$SK2O2SK3!sE,p+057!}J~!}J~!}J~!}J~!}J5~Q?1f0QK!%my'\!}J-!wn1!}J~!}J~!}J56QJ]!s/$4QJ5!}J~!}J~!}J:U!},+!0\$:]!#G6%!}G&4O2SK5!sB,p+!23x$B!}G~!}G~!}G~!}G~!}G0?4Q?5f0QK4!}G'U!}G-!wn1!}G~!}G~!}G59QJ\!s/$7QJ8!x&~!x&~!x&%!/1s%1!0V]&!||$!0V]+!x#&3!|o~!|o~!|o~!|o~!|o58Q!0SV3!|l&!wk~!wk~!wk<!|l&<QJ[!s/$:QJ;p+01c!x+~!x+~|QJ}!#|94!#|BM!s%%!/glK!-Mi&7Q<Q!/gl1=!s20!sa5:H!sI0!0%F-K6!0R~9=!0&^%=O2O4SK7f=!0R{X=Q??O4SK8!0R{+!tZ-O4SK!%mXC!/U]g!$>6?!0Pa$pO2SK:!$Bg0K;!$'zC!%j+U!t4&!2:M&O6SK<!t6C!/VjD!0RMD!0QxD!/V5D!/Un~!/Un6!0P73!/S@&O8SK=!$/}~!$/}033i3~5__x13!s5$~!sG$!/i4~!/i471NQ!0Kj->O2SK>!#^>/K?!0Kg%!s>3@!#iE%<!#H<%AQ9^!$0d+KBQIS!#Hn%1ff=f5O2f:O3QK>Q1VQK>!/S|%QK>!$0M%fIQ1VfJQ1VfKQ2If>!-`}$KC!#t6$!#^d&!ts&D!/T5&KD!<gu&!$1$$!sD$E!<e9$RQ1!sU$!su%!0Kp,KF!uB/!s+ASKG!sSJ!$1-e!/Tr$3~!s>$!0L&VK0QK5QK!8t@$!0L&&!${r$K!#r6$!#~Z&]O1!sE/!0+,$KI!#Hg%!sJ+O2SKJQ!0L&1]O!0L&&!sb,!0L&5!sM$!0L&2!s;'!#xf'!#J$%!su-1R!sg/!0L&7!sO&!#Of'!t%,!0L&3KKQ!0L&'\O!0L&%KLQ!#up'ZO!0L&0!,|1%SKMQC3!#iA+Z!#iA&KNfg!s:-!#t9$Z!$5E'\O1!t^-!w%+!#[~-!#Qd+!#f['!tI+!#yg%!-Xx%fTfXp+01bp+02?p+!:+f%hp!$5W&!1~?$p+!-GN&p+05OO!#4f$!#Ce~!#Ce~!#Ce+?QJZ!s/$=QJ>!#Wt~!#Wt~!#Wt6!#~_$!xg$Jp!}:2O!#{?,!sC,SKP!sb$!s8'!#5u%Q!|+%!su'p+!154~!154~!1540!#I;~!#I;~!#I;;!#<zHr!#I5Q<Q:H!#I50SKR!00w6!0180!#IE/I!0uE;KS!02Z-!0KeP?A!0te0!tc7!0Ke$KTO!-qw~!-qw'!#HKD!#G]D?!/vGZ?w!/x2$K!3`RZ?z!/w0$KV!sgZ!02#<!0J2<?~Q<`O!/vGbMO!/vG^!0q3]g!/wk0!0I,'KWO!$Rb~!$Rb3!-f2U!#3L^:oQ!0mv'KXQIPQIQQIR!$em-fF!#:%'f7f<!#9q'YQ!/ui$G!#HC+?afIO2Q!/uU%bfM!$f8$!0lk$!0I,>KZ!#G^I!#Gjw2!-ucP!#G^'K!7;E&!#<A'O2SK[QKKQKLQ!#DA$!#D/1!#C}7!#==+!#C}J!t>'!#C}3!#Cs+5p!#Cs6!/46~!/46~!/461JBQJY!s/$@QJAp+01[!#`Z~!#`Z~!#`Z~!#`Z4:I!#`UJ!#`-,K7!#^x0!#=gCK8f=!#_Z+!sJ1=!/F<'SK\!#=b~!#=bn!#^AD!0I>D!0Hi,!00H-!#9I~!#9I-!#[}~!#[}AK?QK@QKAQ!#[015f=!#[0&!#Y-~!#Y-oSK]!#8Q/PQKOQ!#8B@3U!#8Lqhp!#UK93p+027!#8VF!#UK~!#UK~!#UK2EQJX!s/$CQJDp+01W!#8V~!#8V~!#8V?!|{N!0E~,!#6^~!#6^p!#Hd9@?Q:]!#IJ[?CQ:!/hEE!0F/_!/j3]Y!/j3^!#nw?!s@;Q!0F%f!0EC]_Q!0E$/!sdR!0F%;HO6!s|-?!2nO9!#<V~!#<VgB!0Eyi!#<_1!#Nc$A!#pP'C!#j&'1ff>f6!4[S$!sC&F!sM+!%6=$!#pr&1VfLQ!#pm-KD!=[&&KD!=X/&KEfRO2Q!#p?N!#>4~!#>4n!s+$7!#>7@1R!#=0+!#f$/!#>P4!sN,!#>Ph!#?H'!#>P&fa!#>R0!#>MBU!{n$!#>M~!#>M~!#>M+GQJWQ8bQ>UQJF!$;G~!$;G~!$;G,KM!yL,!x@$!$;8~!$;8~!$;8~!$;8~!$;8/@NQ!0CW3!1FW%!wk/a!$;8~!$;8~!$;83JQJV!s/$HQJI!x#~!x#~!x#%RQ!0AX,!/fG%OO!&mR~!&mR~!&mR+!wY~!wY~!wY$VQ!0>y3!|Z&!wk-1c!|Z~!|Z~!|Z6MQJU!s/$KQJL!#Q[~!#Q[~!#Q[9!#EkG!0>C9!s+5!#a`&6!#zO3!1,L7KSf3Q@:O4SK^!3W,?:K!sf2!s2,!1,Y0!4`_$!#z1/!#yk~!#yk~!#ykK@\!#SqG!0?+D!$Bff!1C/D!1BhD!1BI,!0=a8O!#wr~!#wrT!|f\!#w]11VQ1Rf<f5O2fBO2Q?XQ!%Je$?XfGO2Q!%JQ$IU!0+c&IWfMO2QIX!1g='!#Nw~!#NwZ2!0=rJ!#N_+KQKLQ!0=r'!#NS2!#f$U!#NLK!t?'!#ev21k!#ev5!#wI~!#wI~!#wI<!#eX~!#eX~!#eXg!0=`?!#;+67!#;+B!#:t%@;!#9|~!#9|~!#9|M:]Q!0=]0K!#7T~!#7T]!#`Gv!#7o3fBQ1R!1RP$!$0-%X!0NU&?X!#`:%!1#+&1VfJQ2If=!0=~1IU!1v_&IU!#`A&IWfP!#8A$!sW$!0=~k!#8H~!#8HAp!#`;N!0>8'!#7T/!#8c:!#`1i!#8c@!#`/BS!{P$!#Lt~!#Lt~!#Lt+PQJT!s/$NQJO!$M{~!$M{~!$M{0KI!s+$!$X@$!$T0+aO2SK!/qi%!$X/&p+!2vV~!2vV~!2vV0!$MH~!$MH~!$MH}KRf<Q@d!#=H-!$K3~!$K3~!$K38!$JlD!$JMu!0>,<@g!$JM4!$H:~!$H:~!$H:I!$H-?!$Gu$1RQ2_f<O2!$G|'!$G@~!$G@}_QKJ!$G-S!$d,T!#7?&!$G-=!$c{8!$G-~!$G-~!$G-2S!-x#%JQQJRp+01g!$G-~!$G-~!$G-r!$}t~!$}t+!$E3~!$E3,!0>:+!$yo~!$yo4!s+$!$/7YQ!$A`1HQKI!~tB!$o5'!~~k!$p}&!$p,8C!$p,~!$p,~!$p,R!0>JJQ!0>E'9!'[Y%Cj!'Xj$Ck!,Z%$K`!0;Y$Ka!%]]$Ka!06N9K`!0;Y$Kb!sO&b!sO>@O2SKc!sO&c!sO>AO2SKd!sO&d!0;Y9K`!0;Y$Ke!sO&e!08k9K`!0;Y$K!>UQ%Kf!tI>DO2SK!8p3%Kg!sx>EO2SKh!sO&h!sO>FO2SK!>U;%KiQ!0;Y8K`!0;Y$K!'<b%Kj!0;Y9K`!0;Y$K!0@;%Kk!tI==\O2SK!0@;%Kl!ul==]O2SK!0@;%KmQ!0;YFKneQKneQ@yQK`QA;O2SKoeQKoQA=QA>QD!03\%KpeQKpQ8b!0-q+:QDNQAGO4SKqQ!0/2-!s?%JO4SKr!s?6MO4SKs!%qH$KtO!0/+3!/RN&SKuO!%p%+KuO3SKveSKwQKv!%pe5=!%pe/Kx!sb+JQKxO3SKyeSKzQKy!-s'w!#<>-!#<b:!-s'XAwQ!/wL6_O!%fv-K{!s=,!~p$O3SK!#3k$!#RY~!#RY~1!/wL4DN!/wL$K}!%ud$K~O2SL0Q!'+7$K}!v/&hO2SL1O2eQB4!z0$!/wG+QB6!-oU+!zM$!/vt&!s1%!-oG3KqeQ8bQKrQKtQ!/<B7?!+b>&L!}L$R!s@12!/vt0!/?/4:Q1_QL2O!/<F-L3O2Q!{N%!zp~!zp|B@QBCQ!z=~!z=~!z=0!/sn$L3QBD!/8V+:QL2Q3A!wf~!wf%!#I0F!wfZ!'<g8_O!%iL-K{O2!#3Z4L!%Ys~!%Ys~!%Ys'!|f~!|f~!|f%!'>G%K!3F-0!+1}$!wq24SL!5C'$!wq~!wq~!wq%!/5M-B\!/5;-B_O2!+5-$o!/k-4>!#?#&L6!#>C,L6O3SL7eSL8QL7!#?#5?!#?#/L9!sb+LQL!{b$:eSL;QL:!/6?5C!#8S'<!/6?$L=Q!/5R'L<!/6?$L>O2SL?!#8X$!sG2!/6?'L@QBbQL=QL?!sJ3BcO2SLA!/6?$L=!/6?KL>QLA!/6?bL<QL!+xG&L<!/6?8L@!&3y+DO!&3y%L!5>1'!s>'!&3y7FO!&3y7LC!&-K+B!%BF&L!&1>&!s>+!&3y7D!&3y8LE!&3y+!5?O&SLF!sd'!s>'!&3y7HO!&2N7LG!#3?S!&3y'!5}j&SL!5>;&!s>+!&3y7!5}m8SLI!#94S!&3y-!5yt$LJ!&3y2!7]{'2TQ?k!tB3K!&3y5X!&/%5LL!/hS;!3nc2!sU$M!xc,W!~'+NQ@P!&3y5Y!&3y8LO!'Ct+[!w%+P!sd'!s>'!w%/K!&n$1SLQQ!/hD-!t8'SLR!#3&%!5?-&LRO!/hD9[!#3[-!t,3TQ:<QKN!s{&U!tU'N!+k195\O!+k1<LV!&5,+!tC'SLW!|70!uf%!/hA4]!va:X!&5</^!y9%Y!&5<2_!y9-!&4K-`!xH2!sy$Z!&5K5a!yH7[!&5K;a!yH7\!#5&+!'Ej2!#s?%[!4uJE3Q6\O4f3!$21,!s2:O4SL!6i]C!/gi-!sH9!&i2OC;O8O8SL^!#b%N!v6,C>!#:n%3!'31-4!'3111VQ8zQ2If4Q1ff3!-#1'!x51_!wD-!#n|/f0flQ!/gt'bO1fNfYf]O6SL`!tq$!#?v~!#?vz!u&$!#`0'!#eD$!/gk?K}!#>L%aO2QL1!#Ob@aO1Q!/gV:!#Y$$!/gV,!/gH-!sC$!/g:&!s1%!#Qv4r!#Qv$s!/g:;!&J:'Lb!#Qv$L2!/Dp?!u'%b!#Qg0c!#Qg~!#Qg~7QC8QCJQCK!#Qg~!#Qg~!#Qg1CHQLcQ!/c?-:QLb!#Qg~!#Qg~!#Qg$!'[6$!#Q2~!#Q2~!#Q2~!#Q2~!#Q2/!+gr$!#Pb~!#Pb~!#Pb9CS!#Pb-CUO!#Pb,!#P4$!#OV>!#63$d!#OV%e!#Ni,d!#OV%fO2SLg!#OV%!sG1!#OV+hQBbQLeQLg!sJ3!#OV$i!#OV%e!#OVLfQLi!#OVcdQLd!#OV&d!#OV9hQLBQLCQLDQLEQLFQ!#LwULHQ!#L&ULJQLKQLLQLMQLNQLOQLPQLQQLSQLTQLUQLVQLWQLXQLYQLZQL[Q!#DR>!#CRE!/]W+!#B_[\Q!#Ao<Q!#AV~!#AV~!#AVM!#kq$La!#?FDK~O1Q!/]$:!#AK$!/]$,!/\r-!#AK$_!#AK+!/\d5Ks!/\d+Q!/\_'!s`%bO4SLjeQLjQ!/[~+Q!/[y-8VQCfO3SLkQ!/[Y1<Q!+YK1@!+YK6@O!+YK0!s6-7!s61!$&@$!/Z>,g!sF2h!sF1!$M>$!sV-n!s62!sF2!$LU$!sF-u!t-2v!sF+!+YKBSLl!/[V+>p+05?O2!/[S/;Q21QClQ!/Z_K!/ZW'!/ZO'!/ZG'!/Z?'!/Z7=!/Z/;3Q!7~^%LmO1SL!t]'!/Y}'C|Q!/V_CL!tj$!/V>'!/VU$LnO4QC}O3SLpQD0QD1QD3Q!/JI$D5O9SLqQIZQ5PQ!/Il3!s@$O4SL!6g^%D8Q!/Ig1!z+%!/Ib4Ll!/Ib4Lr!/Ib%!/IO<QD>QDPQD@QLqO1SLs!/82,!,rD,DDQDEQLs!}e$8VO3SLtQ!/88BLq!-p3+!/7v8I!tD&uO2!/7~1L!s@&vO!/$N-!#3Z%!/Dn5DSQ!u20L!=/I$?QDGQ!/4iD!tx/O!tx5SQ!tp-!|:%Q!th:!'l,GD[!'kn-E!'kn%!/4R$p+05B!'kn$@!'iw2F!'ka'CfHO!/@sSDW!vB=!''k$B!/++A?!sj$q!-oH6!=DU%5?!,[S0!vb+W!vb/W!sP%!vb4!tw'ZQLs!/:;,!tw,TQ!/3$ADZ!x;0!//M+!/9~'Z!tW/!//M%!tW2!x3Ib!x3/I!x3&Hp!-}R&F!x3%D!x33J!x3+GfLO!/9dSC!+k}8G!#9X6G!#9X1G!#9X1G!#9X1D!#9X1G!#9X1D!#9X1D!#9X1D!#9X1D!#9X1D!#9X1G!#9X1DO!+k}Q!w9$F!+k}&Ls!/9a,!yJ,XQ!/,T?C!vw&D!vw9H!vw7H!vw2H!vw2H!vw2E!vw2H!vw2E!vw2E!vw2E!vw2E!vw2E!vw2H!vw2E!vwSFp!we$!-qA%Lw!~S:!:|U%5C!~S1!/9I&Lw!|z-Lw!sP%!|z4!wu2!/9@&G!#4:ADQDa!~J0!/-y+!/6#'a!~J/!/-y%!tN0!~HIf!~H/M!~H&!/&I$p+05J!~H%H!~H3N!~H+KfPO!/5eM!v',!/5\&I!v'BGQDe!wj:!:v2%5G!wj1!/2='e!vB/e!sP%!vB2!t7-HQDg!w<0!/$X+!/-|'g!sx/!{V%!sx/!w:It!w:/Q!w:&Pp+05Op+05N!w:%L!w:3R!w:+OfTO!/-bSJ!~k&K!~k9O!~k7O!~k2O!~k2O!~k2L!~k2O!~k2L!~k2L!~k2L!~k2L!~k2L!~k2O!~k2L!~kSMp!w7$!#6d&!xk-!-tW+!/-E0L!v]9P!v]7P!v]2P!v]2P!v]2M!v]2P!v]2M!v]2M!v]2M!v]2M!v]2M!v]2P!v]2M!v]SNp!%EN$!#6J%x!#5j-!}X$K!|+1!{f'!vy'=!,z3%DuQDv!-x9%LmO2SLy!s\+SLz!/,I2!sg/!wb/M!wb9Q!wb7Q!wb2Q!wb2Q!wb2N!wb2Q!wb2N!wb2N!wb2N!wb2N!wb2N!wb2Q!wb2N!wbSOp!xP$!wb'{!/,I,L{p!{0$Lp!wb3!#6[,!8qW%5M!#6[0!/,I0MQ1!,z~,RO!/,I:!4u_&!,{Y3R!$/:&1Q!xb-!#8[$!/,I$Lz!-#7%!+ck$!/%49!:s:%5O!t|1!/%1/O!tH0T!t{3>`!tl4T!tl+SL|!to10!/%-@O!t^&N!t^1!/%'0N!t;0S!v\<P!v\;S!v\8Q8~fTQ!u#'!/%:'!#7h$fV!s_$fX!-Fm%bO2SL}fUQ2[QLyfTQDyQ!-|B:Ly!v%%~O2SM!-|B2M!-|B-YQE1fU!tt&UO!-|=,!6^[+UO1O2fV!-|=%UO1Q9b!-|=%UQ1E!tw+O3fUfT!-|=:WO!+Km5W!$2w4!s>$Y!$/L&M!$/-1!'-E:!sW$!'-E1M!&T2'!sJ+p!&m-3!+N'QY!u<7Y!u<:!$1b'M!$$C1!-|s1M!+5G%!$A@-!8eE%!s2'p+!4RY2!-|sH!wt$!-|sCbO2SM3O!-|s/!-qQ~!-qQFpB013d!@E8$!-qL0!tx%!-qL+!-lK~!-lKM!tx4C!tx&!-lK+!-gJ~!-gJM!tx4E!tx&!-gJ+!-bI~!-bIMV!-bI,UQ1EQL}!#3s+0O3Q!-bD,VQ9afW!{3&4p+05TfY!-bD&P!-bD1R!-bD?WO!-bD6]QE?Q!-`W3R!-`W<W!'bh$!sh,YQEGQ!-`0{!-_}-LmO2SM5!+V{GM5Q5KQ!-__OLm!#5Y$LmQ!-_T;!$19%9bQ!-_I6M4O1SM6!sJ%M6!-_I?!-_$4!-Vw/b!wo$!-^{/EV!#d;%!-\\8!-\H>Y!sw/!#=@'!-Zq\W!#?G%V!#?G$!#P`,[!#P`%!-Uh$p+05X!#P`$V!#P`2\!{<&7!sP$f^O!-ZqV!-Z]>[!uk/!-Z]'!-Z/0!-Ys;M7!s_&!-Ys'!-Y3T[!vD&Z!vD4_!vD&!,eI$p+05\!vD%Z!vD3`!#S~']fbO!-Y3P!-Xw>^!v;/!-Xw'!-X7$EcQ!-WTC!-T0,!-St<!xN$8p!-Sw&SM9O3SM:!u9HEjQEkQ!-V,Q!>nj%5!>nj35!>nj%5ep+05d!u/$!w8%a!u-3g!w8+dfiO!-U|na!tl&!-Hf%!-Uh,e!tl&!tg%!u@$!tl%`!tl3f!vt&;!sP$fhO3SM<!-Uh\!:x9%!-L9&M=Q!-UT,!:x<%!t_&!u8$!td%_!td3e!vR+bfgO!-UT<M8O1O1SM>Q!-UT+m!zc+!-UT&M>!-UT+M?!t]+!z$,M:f9f!sN$7SM@Q!-UO%mQEyQM?!-U;2!+rC&SM!+h-$!sS$M=!tD+!-U;0_QF:QE{O3QF;!#N235f?flfh!-Ta+!u2,!-Ta&F6QF8!#L~/!-Nn$!-RS?bf!zt/!sy'!-RS0a!#N:/f!#Nm1fo!#N]3f!#R;90!-RDIc!-RD%b!wO&B!tg+!-RD/b!tC0g!tf3p!tf4g!tf1SMC!ti1!-R>Ed!vN%c!vN1!-R>0c!tC0h!tf3q!tf4h!vN>!-R>2!v'/QDqQ!u:+!#>q$!-R7XM>!-R7+M9O1SMD!|<%E!#q3$!-R2$cQM9!-R2%MF!s=$!-R,$oO1SMGQMDO2SMHQ!-R$$c!-Qp&!sD$IO!-R$&M9O!-R$%^f>O5SMJO2SMK!$~&'ME!'o}$MFQMKQ!-R$'!tJ$!-R$/!s8'SM!%jJ$G!s;'O2SMM!,7\%!u%%O3SMNO2SMO!-Q{&MLQMO!-Q]%!&~t$QM9!|P$7QLy!s?3!t|$QF4QF5Q!-Qq$cQEo!s?'p+05!,`o$NQ4iQM!;X~$!,vN&MA!#SG&flQMAO3SMPeSMQQMP!$h75a!$h7/MR!sb+nQMRO3SMSeSMTQMS!$d|+!-Xk&SM!$[l&!s>+!$d|7!{k+!$Tf0MV!$_?+c!$d|&M!$[k0cO1O2SMX!$e#5e!$e#8M!20A,g!#Tm'!20A0gO!$e#8iO!$cT7M!20A\60!tQ+!20A/60O!$e#762!tQ:]!$e#^!-PA$SM!20A26!:?s'2!-Pq08O!$^l4M!20A569!$^l5M!20A;!-M5$O!$^l0Ma!xu+6!5aI&SMb!xu/!t^%!-Qq5:!$ab8Mc!#[6'6!1x|&SMdQ!#[9,!-N&$!-Qq5>!wG:e!$eT-!tG+SMf!|G&!'yo&Mf!$eT96<!$eT=Mh!-Qq/;!{u+i!t5&j!t,'i!-Qq:=!$ef=Mk!-Qq+!%4@'Ml!w&0<O!$ef76>!w&:m!-Qq/!,|2$Mn!-Qq2@O!$ef76A!yx7o!-Qq5B!yx7p!-Qq;B!yx7q!-Qq:CO!-Qq=!7u='2TO3SMr!#`\&6!<'B$5]O3SMs!#`_,!%4E~!%4E}!vb$F4O2eQ!#8s$!#8=$MUQMVQMWQMYQMZQ!#5[UM\QM!18PTM^QM_QM`QMaQMbQMcQMdQMeQMgQMhQMjQMkQMlQMmQMnQMoQMpQMq!%#u'Mr!#e[-6!:#$%!w}14SM!v]%!w}~!w}~!w}+1fQF4!#mJ+F5O2!}<%u!%9,$Mv!-Qq9e!#5j'w!#5j-!#=W&!#i}3!#<6+x!}i3yQF~Q!-K+,!sQ$H!s0&p!#ks$SM!uI%!#kv6!#od'H6!-Jr$M{!zJ$Q1RQMu!s?&2gO2SM|!#\N$:!zd~!zd%!#<LF!zdY!$ar$!#3;~!#3;~!#3;47!#3;~!#3;~!#3;$!$a~$!~k~!~k~!~k77Q!#y#$}!~^&~!~^1MwQMyQG=QG?Q!}IDM{!xM$!s1$}Q!}3,8bQMMQMNQ!-G8$!#X},p+05`Q!#^A'p+05Zfofn!#Ko&[!sQ$O1O!-G80!s80e!s8-!-G8uM5Q5qQ!-FsLLm!-FsCbQ!-Fn-b!-Fn5bflO2!#]`$N0O1SN1!-Fn'QGFQN1QN1O2O!-Fi0`O!-Fi%=p+039!sB'l!v>,!#5\~!#5\~!1Nl&!-Fi~!-Fi1!xe&!-F?3!-E|[!sw&!-E_mLm!-E_6Lm!-E_OBO1O2SN!}k$!s8+!-E_,!s@3!-E_~!-E_~!-E_=bQ!-EZ6!#VE$N3!uu+!/53$!-EZ5bQ!-EU&!sT3!-EU6b!sF&!}H$!s9$N1Q4nQN0!s7$OD!-@l%!-E$1_!$;D/H6!$;5/cO!$;50!s6-7!s61!-#^'!$;5/!sF-h!sF1!$;5$!sV-n!s62!sF2!$;5$!sF-u!t-2!,u;&!$;5Pa!vP%!-@5+Lo!-D{+H_Q!-D]'H_!-D]0H_!-D]'!-D51`!$?58d!$?56d!v~2d!v~2d!v~2a!v~2d!v~2a!v~2a!v~2a!v~2a!v~2a!v~2d!v~2a!v~Sbp!wl$!v~1!-D5+!-%'2a!-D0-N4Q!-D%'N4!-D%0N4!-D%-ef;O2SN!6\f$!+^r&!-Cw-!-=}&N6!sF-!,w'0eO!&t?&!Aqc'SN!6]?,!-Cc1!/3s'!sN$8!sN-!-CY0bO!-'~'N9O3SN:!sN'!,wM0e!%q^'!tM-!uL$<O2SN=O2SN>O2SN!$+H$!-CO,!#t@%!,zJ%!6L~$!-CO'N@!,wu'SNA!-C:-!-C01eO!-C06!-B~-e!vb'B!sF-!-Bt,!sF$SNCO3SND!sI-uQ!s:%E!s:-!-B`,!s}+FQ1VQ!-BH-!-B>-e!-B>+NG!sF'}!sF2!-B4$NHO2SNIO2SNJO2SNKO2SNLO2SNMO!-=Q&!-B&<f!$0{3SN!-9&0a!$1c$NNp+02lQH5Q!-Au%Q!-Ak&NBQNM!t8':Q!$1C6f!$1C-SNO!t03{O2QNOp+02hQH:Q!-AW%Q!-AM&NDQNL!t0'!-AC8!t02P!t03}O2QNPp+02dQH>Q!-A%%Q!-@w&NEQNK!t0'BQ!sf461!sf+`QHBQ!-@S%Q!-@I&NFQN!->=&!-@?9!tp2Q!t033O2QNQp+02\QHEQ!-?}%Q!-?s,NI!t0'IQ!-?S1a!-?S-X!sG$!-?9$Q!-?/&NGQNH!sf'M!tp0!yl'f!->}2NR!t336O2QNRp+02TQHMQ!->c%Q!->Y,!->O9f!->O2NS!t&37O2QNSp+02SQHQQ!->5%Q!->'5N5e!uI$?QNA!s/$6QN>!tN'!-=y8!-D]0NT!tK21^O2QNTp+05PQHUQ!-=_%Q!-=U&N7QN=!t0'!-=K;f!#6S'c!#5+&!t?'U!t?3eO2QN!zy$LQHYQ!-=-%Q!-<|&N8QN<!t?'!-<r;c!#7=,!#y8%1QGaQ!-<e&N:QN!-K^&!-<[<c!#7[,V!u%,W!u%'!#:V3b!-<[&NXO2SNYO1Q!sT&NQNXQ1!-<[1!s{+!-<[&N9O2QNYQHfQNXQHiQ!-8@3!;vQ%!s2'p!?cI%5X!-8@8Q!-86,!-8+<f!#9k'!we4Z!we3tO2QNZp+05CQHmQ!-7j%Q!-7`/N@!-7`2!#=&9!#:K,1!#9h1!#=+6!sU0!#:A2!-7`0!sy7!-7`0!sH-!sE%!#<w6!t@5!#Kd$O2QNAO!$>~&!uT;1aQM<O1SN[!uUI!sN$!uN;!sk6!uG'!sA,!u@>!t',!u9+1!#?$,M<O!-7`?eQM<f;O3epB213h!s+$!-7P,MHQMJ!#?<%E6Q!-7K'N!$0#$ffO3O1SN\!-7K$MGO1SN]!uC,!-6/&uQ!sI%u!sI&^O3SN_!tw&!-7A$!s?%`Q4]!sR$!-7A$N`QN`O2SNaO3SNbO!-7A&N]!#@z$N_QNb!|s$!t8&N^!#X''Na!-7A$!-6`%c!#Kj,!s06p!$%<$!$%Z&!sZMp!$%u,!-77$c!sH2O3!#gm~!#gm~MqQH~Q!-5l,@O!-5l~!-5l~!-5l-Nc!#c25!%x'9g!#w]5Mx!$[20!#n=%AO3SN!u|%!#cr6!xr%!$[;:!x0/!$-%'!:#c'!#|',!$,$%!%fN4i!#|'7!#q@+kO!$\<5!9A7$!#q=4!/Wm'N!;t:1!-5l1Ne!$\<4!<#:%!s2'p+05G!-5lB!w`$!y4$3!y4$3!y4$!-5D'Mv!-'Y,!-5?-cO!-5?-Nf!#r/-!sH+!#5k$!-'s0cO1!#r[1!s>,2^O2SN!4IH$Nh!-+,2!s`6!s>+2ZO2SN!&8v+RQHZ!sS/HZ!#7I$SNj!-+?$NhQNj!y1&!xq8c!xq'MX!xb6e!xb9I<Q!-2W,hO!-2WDNh!-2W&!|'8!#sS$!{C>!$cRCg!z<7g!z<:!$53&SN!%pH1!-2W1Nk!z<5i!z<-!9Me$5C!$cRIM~!y|-Nf!#nS-!ybE!sR,!yP'l!yP8!sN-!y>3!sA,!y>,m!y>&lQNmQIAQ!-05,d!xF,QNl!-050M@!-05'pB013!0]x$!-/}C!sL$!-/ui!yp$q!s+$r!s+$!$B[%!s2$!-/`%!s+$t!--VF!-/QD!sL$!-/Ji!tr$w!s+$x!s+$y!s+$z!s+${!s+$!#9U$;i402T!t&$40!--J&IEO1g066!yJ$!8EJ,p!&MU&5p!&Md&3p!4/3&!zh$0p!9T3&dp!:Of&\p!:Y@'p!7U,%!9Tq2Vp!:`X0p+04Rp!:id0p+04Np!:tL0p+04Jp!;#{0p+04Fp!;4$0p+04Bp!;@t0p+04>p!;NW0p+04:p!;\h0p+046p!;ka0p+042p!;{T0p+03np+03mp+03lp!<A=0p+03hp!<F$0p+03ap+03]p+03Yp+03Up+03Qp+03Mp+03Ip+03Ep+!=;w%!#u6$p!=JG&1p!=XG'p+02kp+02gp+!>R`%_p!>_l&Wp!>q=&Op+!?6i%Gp+!?Ib&p!5h~&@p!3j]&8p!4Ez&0!#O0&1hp+01gp+01cp!45'&[p+01Wp+01Sp+01Op+01Kp+01Gp+01C!AiP$fxftfpflfhfdf`f\fXfTfPfL!0NT,!0NP+;f8f4f0p$2@!zR,n10212K124!9we&I1112O!{$$!,|]$!#3+$}!sTKi413HM1pB2141i422!s2&2i432s!s2%3i443HM!|`$44i452r'!s2$5i464Hput!s4$6i472El!s2$7i482E!s>%8i496H!8PA'49i4:2H!sB%:i4;5!sA,;i4<1!s@%<!$aBQ4!<M2%4!<M2,SN!$_&%4!<M5%4gp+04fp+04eO3SNo!sW%!-731!$Au%Q1aQNoO1SNpO1SNq!$Kx,NrQ!-:;$!$ZC/Q8}Q2w!sZ$Q2RQ!sX&O2SNs!$iN$3H!sw&tQ8{Q!s}%uO3!-8w2QNr!-8x@4hO!-8x7QNsO!-8y$QNtQNuO3SNv!tu/Nv!9Ap=!tH&2K!uO5Ns!0L5$!s|&!9At3QNs!-9X&QNtQ9jO2!sO&!-9W;101!-9eRe!y%B!x\-!xH'!:_M'hO1QNo!:_MFei4=2NB!zC$=i4>2NH!s2$>!zOS!$dY%4!$dY34!$dY%4ep!#8n&cO3SNw!sT&!u&'fO1QNw!u&J?3Hh!}e%?i4@3CdtpB014@i4A3C!0r5$4A!#;t'0!#<B8i4B3Cto!sS$B!#>{Bi4C3Cti!sS$C!sSED5Coutb!sU$D!sUEE4Cin!sT%E!sTEF4Cna!u-%F!sTEG4Cao!#>%$G!sTEH4Cn!sT&H!sTEI4Cna!v3%I!sTEJ4Cai!t&%J!sTEK4Cn!sT&K!sTEL3Col!sS$L!sSEM3Ci!sS%M!sS?!#A_$N7Rhold64!z-$Ni4O5R!0z]&4Oi4P5R!0yR&4P!z2EQ5Routp!sU$Q!sUER4!sU$B014R!uOES3Rin!sS$S!sSET3Rp!u|%T!sSEU4Rl!%?a$4U!sTEV4Rpt!sT%V!sTEW3Rnh!sS$W!sSEX4Rhv!t%%X!sTEY4Rnx!sT%Y!xYEZ2G4!sR$Zi4[2G3!s2$[!wkE\2G1!sR$\!sR'!-R7;4]3G!7|;$4]!u5E^2G8!sR$^!sRE_3G!+lr$4_!sSE`3G27!sS$`!sSEa2G2!sR$a!vaEb:Xwbits_rng!|?$bi4c9Xwrap!s9+ci4d3Xfg!sz$di4e3Xbk!s3$e!w2Ef3Xh!}2%f!u0Eg4Xms!t6%g!sTEh4Xr!1-J$4h!sTEi3X!|z&i!sSEj6X!1+X'4j!y<Ek5Xli!1-S$4k!t,El6X!1-_'4l!t,Em5X!1,h&4m!sU?!xC%n4M!v7$214ni4o6Fdis!#:{%oi4p5Fle!#:\%p!tJEq6F!15:'4q!sVEr5F!15X&4r!sUEs5F!12?&4s!sUEt4Ffl5!sT$!-]YD4u5F!17W&4!-][D4v3F!y9&!#U7Ci4w4Fb!#@I%w!sTEx5Fjta!w;%x!sUEy7Fm162!#MG$4y!sWEz6Fn!19^&4z!sVE{!xs$!sU%{!sUE|6Fflus!#8D$|!sVE}3Fsv!sS$}!zmE~6Mmap_W!zo$~i50!s6%PpB2150i51!s6%S!s6$1i52!s6%Z!s6$2i53!s6%f!s6$3i546Mleftc!s6$4i555Mou!s5&5i563Mfr!s3$6i573Mzs!s3$7i584Mo!#P>$58i594Minp!s4$9i5:4Mwin!s4$:i5;6M!{{&215;i5<5M!{[%215<i5=5M!v|%215=i5>3M!-bc$5>i5?4Mrod!s4$?i5@3CSb!s3$@i5A5Csp!8|D$5Ai5B3CP!v3$5Bi5C3CI!s3%Ci5D3CI!v=%Di5E3CS!s@%Ei5F3CS!s@%Fi5G3CSI!s3$Gi5H3CZ!sM%Hi5I3CZO!s3$Ii5J3CZ!sM%Ji5K3CZ!w0%Ki5L3Cf!sZ%Li5M3Cf!t%%Mi5N3Cf!sZ%Ni5O3Cf!sZ%Oi5P3Cf!wa%Pi5Q3Co!sg%Qi5R3Co!sg%Ri5S3Co!sg%Si5T3Co!sg%Ti5U3Co!sg%Ui5V7Cnofas!w\%Vi5W6Chook!vz%Wi5X5CTOT!yb$5Xi5Y6C!zg&215Yi5Z3CWB!s3$Zi5[3CP!sP%[i5\3CI!s3%\i5]2C!tN%]i5^3CZ!tu%^i5_3Cs!xr%_i5`4C!#6V%5`i5a3G25pB015ai5b3G18!s3$b!{W'0!#;Z:5c3G22!sS$c!sS+!|Y;5d2G9!sR$d!sREe3G!#39$5e!sSEf2HF!sR$!#=/=i5g3Hb3!sM$gi5h5H!1@F&5hi5i2CI!s2$ii5j2R!s2%ji5k2HJ!s2$ki5l2HX!s2$li5m3HRC!s3$mi5n2HM!s2$ni5o1!s=%oi5p1!s<%pi5q2R1!s2$qi5r2r!s2%ri5s1c!s1$s!u@$Mi5t1v!s7$to").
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6. Import InflA_Type.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ArmTYPE2.

  (* [comment removed for export] *)
  Lemma typedo_core : forall v s c r R M,
    ictx v -> (is_mode s = TYPE \/ is_mode s = TYPEDO) ->
    ENTRY v (mkW s c r) R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x5ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_TYPEDO ivar_16 (cv_flush v) (mkW s c r)) R' M' pc'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Type2 ()) [] "#>q'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4p'5p'6g0000g001AS10g002gS11g004ES12g005cg006OS13g006mS14g007RS15g0087S16O1O1S17O1S18g008\S19Q13Q15!s%4!sR&:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1AQ1@g009?S1BQ!sv&;!sd%CO1pB1000S1Dg009af5O1g00G<S1Eg00GVS1Fg00H0S1Gg00HNS1H!sJ&IlS1IO3Q1FQ1GQ!s=+KGS1JO3O2g05\7S1Kf7g00<ES1Lf6f5f4O3f3f2O4g068:S1Mg00CAS1Nf8!sf$DRS1O!s2%1?3S1P!s2&BkS1Qf8O1Q1Lf7f6f5O3S1RO5f1Q1Kf9Q1Lf8f7f6O3S1S!t7$4g00O<S1Tg00;3S1Uf:Q1Lf9f8f7O3S1Vf5O3Q!sE$=`S1Wf:Q!s:/?0S1X!s:$!uC$`1S1Y!sI%6O3O2O2g00^GS1ZQ1A!s%$ZQ1D!s%$Z!v0$G!sm%^aS1[g00_jS1\g00a<S1]p,2fxf:g00bCS1^Q1?g00M@S1_!xZ74!s214!s/'!xf$`O1S1aO1!s$%S1b!s1'!s$,S1cO2S1df9g00biS1eO5Q!tS'2Q!tN$f0O2S1ff1Q1eO5S1gO3g00d:S1hf>Q1Lf=f<f;O3S1if9g069US1jg06;5S1kg00g4S1lf>O1Q1iO3f2f1f0O7O2i203pc'pB0120O2i212M!s4%1O2i222R!s4%2O2f2Q1Uf<Q1Lf;f:f9O3S1mf7!wV$Q1Wf=Q1Lf<f;f:O3S1nf8!s@&Xf=Q1nO2Q1Y!s0$f9!wf%!s]&>Q1if9!sR+>Q1i!sR%!s?$:O3O2Q!x3@Q1[Q1\!vO+>Q1df=!vE$Q1gO3Q1hfBQ1LfAf@f?O3S1of=Q1jQ1kQ1lfBO1Q1o!v1/!v&'!u|'!uv+0Q1Wf@Q1Lf?f>f=O3S1pf;!u0+AQ1Lf@f?f>O3S1q!u;%AQ1qf=!u;%!sL$BQ1o!sA%BQ1of>O3!uTPBQ1dfA!uT1FQ1LfEfDfCO3S1rfA!uT,FO1Q1r!uTKXfDQ1LfCfBfAO3S1s!tw%EQ1LfDfCfBO3S1tfA!}9'OWS1ufFfB!uT$g06<SS1vfFQ1rfB!#4&,g022GS1wQ1rO1O1g02g5S1x!sH&@g00PgS1yfCg00QnS1zQ18Q1_!|\1!#6P%{O1S1|O1S1}O1S1~g00RQS20O3S21!~S$RmS22g02b?S23!sa,O1S24O3!#6O$!yjRFQ1dfE!w<1JQ1LfIfHfGO3S25fE!w<,JO1Q25!w<KufHfD!y6&vfIQ1LfHfGfFO3S26fE!vf-Q1wQ2!uC$Q!v\,Q1yfFQ21O2Q!uV1!su$JQ25fF!sj35!sj6G!sj3!v@PJQ1dfI!v@1NQ1LfMfLfKO3S27fI!v@,NO1Q27!v@KvfLQ1LfKfJfIO3S28fH!uH21Lf!sF$O3S29!uS6J!uS3g00hHfNfH!yI$iZQ1yg00j`S2:!tk$!zB,6O1Q20g00l1S2;!s<-O2dO3S2<O2O1g00lTfOfI!{p&0LdS2=g00VoS2>Q2>g00meg00o9S2?O2g010NS2@!s0$1eS2AfOO1!sc&136S2BQ!s:%g013RS2CQ!#9r%!{m%2D!|--!s%+!sB&EO1S2FO1S2GO1S2HO1S2IO2S2JO2!vT%g013oS2K!t2&!sr$<O1S2L!t_$4OS2M!#<3&14mfPf!sa$TQ2BQ2Mg016>S2NfP!u%&!s=$>Q!s8%Q!#;k1!t]%O!ti%PO1S2QO1S2RO2Q!t_,Q2K!se/;O1S2SO2Q!tU-7OfQfK!tU18_S2TfQ!tU2!s8$!tU1!#=9&2Q!tV%U!#<l,2V!tY5!si%2L!tQ19ofRfL!tQ00[XS2WfR!tQ2!s8$Q1N!s?&2!v]'=!te$:O1S2X!sE-B!s2&Q2CQ!xI%!x%%YO2S2ZO2!s$%g01;@fSfM!tP1WLS2[fS!tP2!s8$Q1O!s?&!tP-2M!s=-B!s2&Q!t50<QfTfN!sX-g01=bS2\fT!t52!s8$Q1P!s?&!t5%E!~~$!}U%!s@$!vc$!v}'\!s8+!sp%!uA'!sl-=!s^+!v-'!{H&7O1S2]O1S2^O1S2_O2S2`!#?3&!sl%!ts,!x<+!t@&!x</!ua+@DfUfO!v;0lfU!tU+!s2$!tO${O1S2a!s\&AXfVfP!s\0QfV!vq+!s2$!u3->O1S2bO2S2c!sg&D>fWfQ!uw,!w'&ERS2dfW!so'!s2%Q!s\%!sQ2FcS2e!sQ-e!sQ2!sN'H4S2f!sN-f!sN-!t[&IFfXfR!s1$J[S2gg01K7fYfS!s9$LIS2hQ2NfYO1Q2!sM%M[fZfTO2Q2hQ2TfZO1Q2V!s@$Nmf[fU!t:&MQ1Nf[!tI%hQ2Wf\!{|%\O1O2!#7/&1P?f\fV!sY,O!sF%!sY$[f]!{,%]!sY0QQf]fW!sJ&\!sJ%P!sJ%g01Rcf^fX!s1$T6S2ig01U=S2jQ2jQ2Af^O1Q2?O2Q2@O2!{+$?!s1$S2kQ2N!sE%RO4g01UZf_fYO2Q2iQ!se+_!se1kQ2T!s:%V!sZ$Vmf`fZ!uw/`!uD%!si-a!si4W!s:$1NfaO1O4!u^+X@faf[!v9/a!ss4b!ss/S2l!sv$[!s=$1Ofb!sv0YSfbf\!sg&!sP%\!sP%P!sP%g01Zffcf]!sJ&Nfc!v,$Q2T!s0%!u[%\9fdf^!sJ+d!sJ&W!s0$1!s7$!sN$]Lfef_!sN+e!sN&[!s0$1Ofe!sN&^_fff`!sN+f!sN&\!s0$1Pff!sN&`2fgfa!v{/g!v-+Tfh!to$Q2W!s0$1Nfh!us0aEfhfb!vk/h!sc-i!sc&[!s0$1Ofi!sc0bXfifc!sT4\!sT%P!sT%g01ckfjfd!sN&Wfj!tW%jO1Q2[!s4%Ofj!sR&e>fkfe!uD/k!t_+Wfl!sa%lO1Q2\!s4%Pfl!tc0fQflff!uH/l!sg+[fm!t<%m!sg%!s4$Pfm!sg0gdfmfgO2Q2=Q2A!sQ%!#6q,2^!#;h$mO2S2n!|_$i7fnfh!sX&>Q2Tfn!y,%2!zP,n!zP/!s\$jLfoQ1LfnfmflO3fjfb!ux$k^fjO1g01m4fpQ1LfofnfmO3S2ofkfc!sJ$nEf!|r$p!sO$oWS2pQ2Nfp!uM%p!~R%20gQ1wQ2oO1g023aS2q!sA%O4g0252fqQ1LfpfofnO3S2rflfd!sA$6ES2sQ1\fl!uE&qO!#>z77O1S2tO1S2u!v2%v!s,%wO2Q2Dg027NS2xQ2xg027mS2y!sE%zQ!#V242t!sB%{O1S2|O1S2}O!#M,$8LS2~Q1Gg029dS30!uI$rO1!u?$7g02;BfrQ1LfqfpfoO3S31fmfeO4Q!u:%m!u:&r!u:9!s+%{O1S32O1S33O1S34!#AA,35!uD$Q!u,814!#@H$36O1S37O1S38O1S39!sc%Q!u0'<US3:Q1wQ31!u0->3fsQ1LfrfqfpO3S3;fnff!u0+n!u0&s!u0;!w=%!tz/<O2Q2XQ!w;$Q2zO1S3=O1S3>!sg-4!s/02]O1S3?!so3@!u1+?GS3A!u1$;!u1-@fftQ1LfsfrfqO3fofg!yQ$B8S3B!#@v+tO!#@d%1!uJ&pQ2\fu!uG&6O1!tv$y!}=%u!vO-BQS3C!#L4%tfsfrO3S3D!tO'!}b'2D1fuQ3Dfpfh!vU+pQ2W!t19N!t10EBS3Eg02FaS3FQ!t',g02H;fvQ1LfuftfsO3S3Gfqfi!t0+qQ2[fv!t05g00X]S3Hg00UUS3IQ3GO!xt/IMS3JQ3F!s>&!t;&Jmf!u]$vfuftO3S3Kfrfj!vl$L>fwfr!sX$KO1O3g02MNfxQ1LfwfvfuO3fsfk!sQ$N_S3Lfxfs!~X$P2fyQ1LfxfwfvO3S3Mftfl!sO$QES3NQ1\ft!yu$jQ2Afy!#4K&!y<+!y$+2!yc'!s%$3>O1S3OO1S3PO1S3QO1S3Rg02RMS3SQ3IQ3M!s]$5g02SjfzQ1LfyfxfwO3S3TfufmO4Q!tN%u!tN,z!#5s'RO2Q!sw$U>S3U!sw$T!sw+V\f{Q1LfzfyfxO3fvfn!uI$X0S3Vfv!#6k+{O!#?20!vX$Y:f|Q1Lf{fzfyO3fwfoO4Q3VfwQ2Nf|O1Q2R!sO$ZNf}Q1Lf|f{fzO3fxfp!sO%xQ2Tf}!#8%$3g02[bf~Q1Lf}f|f{O3fyfq!sO%yQ2[f~!#9a$~!x#&]6p+01@Q1Lf~f}f|O3fzfrO4Q!|>-!sH$!|A,3Vf{Q2\p+01A!|1$!s0&!#T_&foQ1W!s:$Q1L!sb$f~f}O3!t[$lQ1Xp+01B!sB&A!sG&!#K%'E!s%'!#R\$2b]S3!st$B!{@&7O1S3X!#Kk'!sC16O1!sp+!sE22MO3S3YQ2=Q2Sg02d;S3Z!sC&O2S3[!#H]$E!s_5DO3!s>7!#LZ%!#Ty$3\!sK92a!tx92EO1S3]!#LQ&S3^!#JU'!#NS-!tp+!#NV%!t/'1H!s>&g02eZS3_!#Y\,!t4+xO3O2S3`!t$%3[Q2=!sw/_!tI%!s{-!x8$C!t;+!#Rd'6O1!s_,!#Nn'!sU-CQ2D!sH/!uM'Q1Tg02hOS3a!tg,O1!u\'!xQ&idS3b!u^4!uy+!sA,3!xO&S3c!uH$`!sI'Sp!za&3U!s0&!#i/&!so$3cQ3Y!u|&^!uN%g02abS3dQ2ZO1S3e!t5,!#C&$!tD-!#Su'!uH&!u-+kCS3f!tH'1N!v+&!vX%!v[%3eg02l_S3g!te'!t'%!s5'!t'&!sW,!uY&g02n<S3hp!|h&2!ss$!s5'Q1~!s\+!vd,oYS3i!vd1!v;%!s;+!|/1g031;S3j!yb/32LS3kp!xW3!sG-3jS3l!{Q5C!|6:CO1Q!|%7C!|%7!sS$!{y+!#dM&!s$1!#cqN!sz$Q1d!u4$!#cw/p+01G!#40%Fp+01Ep+01DO3S3m!sT&!#d-%!sP$O1Q3m!#d1J!#4o/!uP&DO1Q!#4b3D!#4b@D!x5'2=Q2S!|l&D!|l$!#4W5D!wG:D!wG:D!wG7D!wG0!#4?=E!#4?9EO1Q!#4:3E!#4:,nO!#X@'S!sr,!{F&!t%,!#4I9F!#4I>E!#4I3F!#4I1E!#4I1Q!#4D'E!#4D2!~^&E!#4?<E!#4?0o!sv$n!sI'Sp!{6'U!s0&!#4?0o!w>0!t5'!~21!sC/!xH6E!xH:E!xH7E!xH0!v^&!#5L'E!#5L0EO!#5L;Q!#5G$C!#5G'F!#5G2!#53%C!#5B0CO!#5B;!#5-%D!#5=0D!#5=7!#4{%!w],!s;2!|]2!#53'!uu$kp!y<3!sB,!#5%5F!w>:F!w>:F!w>7F!w>0S3p!#5+:!|w:F!|w:F!|w7F!|w-q!|w5F!|w1F!|w>G!|w?F!|w4G!|w2F!|w<F!|w:F!|w=F!|w1r!sv$q!sI'!|w$D!|w+D!|w3r!wj5!|w+3pQ!{o2F!{o1F!{oDD!{o+G!{o:D!{o1D!{oDE!{o1E!{o?F!{o7F!{o>F!{o+F!{o4F!{o:G!{o:G!{o:G!{o7GO!#=rB!#=pRG!#=p%F!#=p3K!#=p%Jp+01Ip+01HO3S3s!sT&!#=p,KO1Q3s!#=pJ!}W7H!}W:H!}W7H!}W+!}T5H!}T1H!}T>I!}T?H!}T4I!}T2H!}T<I!}T:I!}T=I!}T1t!sd0!s|+!v%5I!v%+!su'!~$$G!~$+G!~$3t!yf0IO!#;y=I!zp:I!zp:I!zp7IO!#;y>I!#300I!#30CG!#30'J!#309G!#300G!#30CH!#300H!#30>I!#306I!#30=I!#30'I!#303I!#309J!w>:J!w>:J!w>7J!w>0S3u!#338!zu-J!zu:J!zu=J!zu1v!zu6J!zu7J!zu9H!zu+H!zu3v!uh5!#9w+u!ym3J!ym1J!ymDH!ym+K!ym:H!ym1H!ymDI!ym1I!ym?J!ym7J!ym>J!ym+J!ym4J!ym:K!ym:K!ym:K!ym7KO!#9w@!#9uRK!#9u%J!#9u3O!#9u%!w\$Mp+01LO3S3w!sT&!#9u,OO1Q3w!#9uI!{U+L!{U:M!{U=M!{U1x!{U6M!{U7M!{U9K!{U+K!{U3x!w;0MO!#7L=M!xE:M!xE:M!xE7MO!#7L>M!|]1M!|]DK!|]+N!|]:K!|]1K!|]DL!|]1L!|]?M!|]7M!|]>M!|]+M!|]4M!|]:N!w>:N!w>:N!w>7N!w>0S3y!|`7!za4N!za=N!za1z!za6N!za7N!za9L!za+L!za3z!uT5!#78+y!yY3N!yY1N!yYDL!yY+O!yY:L!yY1L!yYDM!yY1M!yY?N!yY7N!yY>N!yY+N!yY4N!yY:O!yY:O!yY:O!yY7OO!#78>!#76RO!#76%N!#763S!#76%Rp+01Qp+01PO3S3{!sT&!#76,SO1Q3{!#`wM!z~-P!{A=P!{A1|!{A6P!{A7P!{A9N!{A+N!{A3|!w#0PO!#6|=P!x1:P!x1:P!x17PO!#6|>P!|I1P!|IDO!|I+R!|I:O!|I1O!|IDP!|I1P!|I?Q!|I7Q!|I>Q!|I+Q!|I4Q!|I:R!w>:R!w>:R!w>7R!|IB!vu1P!vu+S!vu:P!vu1P!vuDQ!vu1Q!vu?R!vu7R!vu>R!vu+R!vu4R!vu:S!vu:S!vu:S!vu7S!vu>!#4>RS!#4>%R!#4>3W!#4>%Vp+01!}~$TO3S3}!sT&!#4>,WO1Q3}!#4>J!x`-R!x`+U!x`:S!x`1S!x`DT!x`1T!x`?U!x`7U!x`>U!x`+U!x`4U!x`:V!x`:V!x`:V!x`7V!x`@!vT4T!vT1T!vTDU!vT1U!vT?V!vT7V!vT>V!vT+V!vT4V!vT:W!vT:W!vT:W!vT7W!vT<!|4SW!|4&V!|44[!|4&Zp+01Yp+01XO3S3~!sT&!|4-[O1Q3~!#`SL!x?/V!x?1V!x?DX!x?1X!x??Y!x?7Y!x?>Y!x?+Y!x?4Y!x?:Z!x?:Z!x?:Z!x?7Z!x?>!u~9Y!u~1Y!u~?Z!u~7Z!u~>Z!u~+Z!u~4Z!u~:[!u~:[!u~:[!u~7[!u~:!{=S[!{=&Z!{=4_!{=&^p+01]p+01\O3S40!sT&!{=-_O1Q40!{=P!wi1[!wi1[!wi?]!wi7]!wi>]!wi+]!wi4]!wi:^!wi:^!wi:^!wi7^!wi<!uK4^!uK7^!uK>^!uK+^!uK4^!uK:_!uK:_!uK:_!uK7_!uK8!z4S_!z4&^!z44c!z4&bp+01ap+01`O3S41!sT&!z4-cO1Q41!#LqS!vy$`!w67`!w6>a!w6+a!w64a!w6:b!w6:b!w6:b!w67b!w6:!tj-b!tj+b!tj4b!tj:c!tj:c!tj:c!tj7c!tj6!xxSc!xx&b!xx4g!xx&fp+01ep+01dO3S42!sT&!xx-gO1Q42!#b{J!vU'd!vU+d!vU4e!vU:f!vU:f!vU:f!vU7f!vU0S4!$u1'!$6N6!sS$X!sh6!zh2!tD4M!$6N1fO!$6N&4!#w5&2M!sW&g!#6~'!s5'Q3]O2O2fQ!ta6g!ta7g!taAg!ta7!tE$S44!#5k$!t64h!t67h!t6Ah!t67h!uq%!ul3i!ul1i!ul+S45!#39/!sE,!t\3i!t\3!sZ1j!sZ7j!sZ/!tb3k!tb1k!tb-6!#MP+!sB,XO3g035FS47!s@$XQ!|v%!sz$f0O2S48Q2=f0!sm&i231z!{t$3S49g035dS4:g036DS4;O1g0370S4<Q!s3'PS4=Q1G!s3%nS4>!s3'8LS4?g0390S4@!s;'9[S4Ag03::S4BQ4Bg03:ZS4Cg03;:S4DQ!sQ&Q4AQ!sG$Q!sB%^S4EQ1Gg03<IS4!u[$2MO2S4!s9$lS4HQ!s<%3XO2S4IO4g03=SS4JO7Q!s}9Q!sx$Q4IQ!sc,]O2S4KO4Q4JO7O7g03>3!sb,CO2S4Lg03>US4Mf0f2g03?GS4Ng03?aS4Og03@AS4PO2S4QQ1FQ!s9%af0f!|g$PO3dg03AM!u7%f1O3S4RO4S4Si244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!y--X!y#&X!}J'0i277__arith!sT$7!y$&lO1f0O6i283Xw1!xT$8f0O1!yM4!z=,!yM%!s6&Q49Q4:!xi$Q!xq&Q!xl&Q!xg&Q4?!w39!wJ@G!wJ,!tI'2S4T!wO&!scBT!sc$!w|,Q4LQ4S!vf%!vZ%!vQ3!t2+Q!$,J-!v[&!vP7!vI,n20010!s#$211000!s'$i291H!sK$9!vn%T!~d4!#3{3i!u[%U!#4R4j!sU7j!sU%VQ!~F4l!sU7m!uU$!x+%2M!x#~4HQ4G!woIG!wo0S4W!wrG2M!wm%2M!}U&X!wk4nO1f1O6i2:2_!wL%:!ww&1f0O2!wy-12!s/&!wr,!x?9!x:/!#:{4!#=x6g!#=x9g!#=x6g!#=x/!#:v6!t17h!t1:h!t17h!t1-Q!#:N$!zP3D!~>+2D!~9~!~9+2DO2S4Y!yCIY!~4T!t,%Z!s4$D!~,9j!~,3!#=[7!w%6i!w%7i!w%/!#=p6!so6j!so7j!so+Q!#=\8\!wp+3\!wp~!wp+3\O2S4[!wpI[!wpT3\!#:Q%\!#6tI!vd3k!vd7k!vd,!sU2l!sU7l!sU&!#B@2m!#B@0m!#8i,!sf0m!s{'!|Q&a!|Q~!|Q,aO2S4\!w_I\!|QUa!#6k%a!w_9n!w_5!v02!vp$!zi&]!v0_W!uSBK!uSN4X!x>$]!uKJ!#8aB!sFy!zF3f!zF1f!zF+Q!#[e%!#>s'!#MB&!#WX%!{b'!#Q`$gO!#|}5gO!$HL044!t7$!so,_O2S4]!#5/0!$Gi$!#MW'!t}%!#At'!#No+!sU5!$H@,!sH$!tG,!ug&!#ND+!tV,h!tV&O2fN!uf6i!uf:i!uf7i!uf3U!t6,iO!$J}1!t61j!t6:j!t67j!t63V!t6,j!t6+!vq3l!vq?k!vq4l!vq2k!vq=l!vq1l!tQ+!#VP$!$O0%!ud-k!ud:k!ud7k!ud2!so/l!so:l!so7l!so+!v93n!v9?m!v94n!v92m!v9=n!v91n!v96!uE-n!uE:o!uE7o!uE;21!uE>20!uE3!sU%!uE,!sH%!uE'Gg03AlS4^Q4;g03BLS4_g03C8S4`!sD%Ca!s-%DJQ1G!$1,'2g03DkS4a!s;$!%%N$O2S4bO3Q!s;&yO2S4cO3S4dg03ETS4eO2!#7p&O3Q!#UU+F@S4fQ1Gf!si$gQ!#UU+F^S4h!#;3Sg03GBS4i!uz$6O2S4jg03GeS4k!#K,+g03HLS4lQ4B!#<A`j!#KQ'm!sVBj!#<q,_O2!s^+nO7S4oO8!#9t:i2;4__x!#Sr$;!uL$FQ1Gf0!xu/2M!v]%pQ2=f!zE'S4q!zH%pB112;f0!xr&2O1f3O2!#:`$i2<3_H!#9Q$<!#Lh$i2=1E!s1$=!#LmF!tQ'S!#3u/!{}+k!#4c;m!}P?l!}P4m!}P2l!{10!#>d4!ya+Q!y\;!xeW!x/%SO2S4r!xp0Q4nO7Q!yi+!x@>!x8-!vX&f0!vP$f0!vH'!x$91nO1f2!x$'!ws%!wn&!#>rB!x6<!#5'2!#<n$4]O2p+01PQ1up+01ip+01e!#7J+@Q1yp+01f!%[7%2DQ20O3S4sO2Q2!%@a$Ap!#bh,!%9D$>O1S4tO1S4uO1S4vO2!$0_'!s{7S!s{&w!s{&T!sx&!s[?1_Q1|O1S4x!sc&y!sc&N!sc+S4z!sf@37O1S4{!sf&|O2Q!sWB2]O1S4}!sW&~!t?%!#mN$!t|F6O1!s`%50!s`&_!%<o,!%?k02HO1S5!%<n$52!%6}$S53!s/'4O1S55!t==3\!t8&6O2Q1yQ2:!wj'56O2!#9z%!wM4X!s[&7!s[47!$d%+O!$-pWj!#qQ%i!#qQ3n!#qQ%mp+0!vi%kO3S58!sT&!#qQ,nO1Q58!$7~M!uW'hQ!zm4lO1Q!zU;iQ!zG1m!xI9iQ!z11!sM$S59!sP8|O2Q!sA:!y]0!t:<!yJ$!xa7iQ!xS1m!xS9iQ!xE1m!xE:!t'1j!v%2n!tm9j!v%2!sM$S5:!sP8!v%$!sA9!v%0!t:<!v%<j!v%2n!v%9j!v%2n!v%6!{FSn!{F&m!{F322!{F%21p+020p+01oO3S5;!sT&!{F,22O1Q5;!{FVl!wl120!vX9m!wl12!#3R%<!sP8!wl$!sA9!wl/!sk%!sM7!wl<m!wl121!wl9m!wl1!sM%!wl4!t%1n!uX22!uX%=!tS5n!uX&!sA9!uX02!uX9n!uX=n!uX22!uX9n!uX22!uX4!zDR22!zD%21!zD46!zD&5p+024p+023O3S5>!sT&!zD-6O1Q5>!zDU20!wC24!vV821!w@%!sM+5!sM<!wL0!sM<!wL;21!wL25!wL821!wL25!wL6!t#12!u826!ti92!u82!sM<!u8<2!u826!u892!u826!u82!y\S6!y\&5!y\4:!y\&9p+028p+027O3S5?!sT&!y\-:O1Q5?!y\V4!v{28!vT95!v{29!sM;!v{<5!v{29!v{95!v{29!v{4!s}16!tg2:!tg96!tg=6!tg2:!tg96!tg2:!tg0!xbS:!xb&9!xb4>!xb&=p+02<p+02;O3S5@!sT&!xb->O1Q5@!xbV8!vR2<!vR99!vR=9!vR2=!vR99!vR2=!vR2!s{1:!t>=:!t>2>!t>9:!t>2>!t>-!whS>!wh&=!wh4!%U'%2Ap+02!w^$?O3S5A!sT&!wh-BO1Q5A!whV<!v%==!v%2A!v%9=!v%2A!v%0!sy1>!sy2B!sy9>!sy2B!sy+!vzSB!vz&A!vz4F!vz&Ep+02Dp+02CO3S5B!sT&!vz-FO1Q5B!vzV@!ud2D!ud9A!ud2E!ud+p!#M@$v!t~%!tj%B!wo5C!#OM&_!#OM%C!}&$g00T7S5D!tI&!}/7C!#S9,6O1S5E!sh&F!#7P%>Q2[p+02GO1Q3H!sp'2!srC3O1S5G!sr&H!t\'Z:S5I!t\I14!t_$O1S5J!sm&K!sm'M^S5L!sm0!sj:5!#VF$5MO1S5N!sm&O!uP,W!uP&g00\iS5P!uU0!#<PX!%<3%2!%<332!%<3%2Jp+02!u|$HO3S5Q!sT&!z--KO1Q5Q!z-VEQ!xh&Q!xc%F!w,9FQ!xM4J!xM+G!xM;FQ!x7&Q!x2%G!t'<!wo%Q!wj%G!wj6FQ!wL4JO1Q!wG%G!wG3!t-1G!u35K!u3+H!u3;G!u32H!u39G!u32H!u36G!u35K!u3+H!u3/!yRS!%/h%2!%/h32!%/h%!#An$Mp+02LO3S5R!sT&!yR-OO1Q5R!yRVI!vv5M!vv+J!vv;J!vv2K!vv9J!vv2K!vv6J!vv5N!vv+K!vv1!t+1K!tS2L!tS9K!tS2L!tS6K!tS5O!tS+L!tS,!xIS!$|{%2!$|{32!$|{%2!x:$!~k$PO3S5S!sT&!xI-SO1Q5S!xIVM!v>2N!v>9N!v>2O!v>6N!v>5R!v>+O!v>/!t&1O!t&2P!t&6O!t&5S!t&+P!z@,!w@Q!$s}%2!$s}32!$s}%2Vp+02Up+02TO3S5T!sT&!w@-WO1Q5T!w@VQ!um2R!um6R!um5V!um+S!um'p!x}%M!$tt$!t`$1O!s0+P!s0+Q!t~-5!v/$!$h}'!sb'!$kx%B!s5,!&-w,=O1S5UO2S5V!|y'!sb&O!sb1!s5'Q!sO%!sQ$g06=dS5W!t$-!sN,!ts%X!ts+!s0$!v4$!uj%p+02UO3S5X!u/$g06?>S5YQ1wQ5XO1S5ZO1!s>%@WS5[!s;$!s6%B0S5\!s6-CJS5]!s6$g06DcS5^Q5Z!vg$!#YsYX!yZ&W!yZ4\!u9&[p+02Zp+02YO3S5_!sT&!yZ-\O1Q5_!$i4L!w{2Z!w{1Z!w?+!wh3Z!wh1Z!wh1!s}3[!s}1[!s}<[!s}1!sO1!x`+\!x`+\!x`+\!x`+!uy&!zU$!xG&_O1S5`!#yw$5[!s6$!s1$\!s1,]!s1%5^Q5`!x3_\!x3&[!x34`!x3&!w|$^p+02]O3S5a!sT&!x3-`O1Q5a!x3G!$0%-!w7/]!w71]!w7<^!w71^!w79_!w7+_!w7+_!w7+_!|q+!uL%p!wK$3S5b!wK0bO1S5c!wK,b!wK,b!wK,b!wK&c!wK1!t[-`!t[+`!t[+`!t[+!vZ&!tG/aO1S5d!tG,a!tG,a!tG,a!tG&d!tG,!xjS`!xj&_!xj4d!v?&cp+02bp+02aO3S5e!sT&!xj-dO1Q5e!}wJ!v2+b!v2+b!v2+b!v2+b!wg+!z'$`!tD$O3!vC/!sE%b!sJ,O3S5fO1S5g!vW,f!vW,f!vW,f!vW&g!vW/!wC+eO1S5h!sj,e!sj,e!sj,e!sj&!$cc%!wAUd!wA&c!wA4h!uR&gp+02fp+02eO3S5i!sT&!wA-hO1Q5i!wAK!vU-!x5$!tM%O3O1!uc+!sD%f!sI,O3S5j!uw,j!uw,j!uw%1w!s1$!u|,!vS%i!sZ,i!sZ,i!sZ,i!sZ'!vVSh!vV&g!vV4l!u5&kp+02jp+02iO3S5k!sT&!vV-lO1Q5k!vVK!v5'!wG$!t8$gO3!uV+!sB%j!sG,O3S5l!uj,l!uj,l!uj,!v9%k!sM,k!sM,k!sM%!v7Sl!v7&k!v7330!ts&op+02np+02mO3S5m!sT&!v7,30O1Q5!&#gJ!us+!so$!vw$k!v7+]!sB&n!sG,O3S5n!u],n!u]'!uw%m!s@,m!zP%!uuP30!uu&o!uu44!tY%33p+032p+031O3S5o!sT&!uu-4O1Q5!&qoJ!uY'31!tM$!st$!uu$!u<%!sB%2!sG,!|w%g06F<S5p!#5`'!tC$1O!s0+P!s0+Q!ta-!#D$%FWS5q!sG+Tg00EcS5r!sp&5!sp+5O!tB$3O3!sL%AhS5s!sL;2!sL&6H1S5t!tP&!sB&4O2g06IJS5u!t_&!t%'!s`&!~U%S5v!#=q&!x>$!tr$!xy'r!u_7!tG,Q!th+!sG4!#NK%!tc+!s=&3O2Q!t^+!sr'!sV&!#7w&S5w!w%,!ui0!uW,!uH,!wt&4p!uP/5!uG%g06Jd!wrKp!y~27fAO4Q5w!v4,!x?$v!{DS5!{D%34!{D49!u2&8p+037p+036O3S5x!sT&!{D-9O1Q5x!{DK!t{$6!x128!uv+8!ub%6!x12!sG45!x12!s=&7!x1/!sr'!sV&!#9@,!tF'9!s}+9!sf'!tF1!sG46!tF2!s=&8!tF/!sr'!sV&!#:+U39!w^&8!w^4=!w^&<p+03;p+03:O3S5y!sT&!w^-=O1Q5y!w^K!v1';!uh+;!u=%9!v12<!sG+<!sG1!v1'!s=&;!v1/!s:&:!sV&!wO+!s{'=!s{+=!sP&!s{2!s=&<!s{/!s:&!u{'!w+U=!w+&<!w+4!&I0%3@p+03?p+03>O3S5z!sT&!w+-AO1Q5z!w+K!uf'?!uf+?!uO'!uf1@!s=%?!uf/!s:&>!u1$!#[<&!sX+A!sD%@!sX/!s:&!u7'!v>SA!v>&@!v>4E!v>&Dp+03Cp+03BO3S5{!sT&!v>-EO1Q5!%]%J!uC+C!u/%B!uC/D!s:&!uO%3p+02<Q3!tU$Ep!up&1T!uE%g02^Jg02^aS5|!s9%O2g02_AS5}!s6%!t]$4g02_aO3S5~!&R]$!t7$!&R`'p+03I!$@-%S60f1!&Re&a8S61Q1?!#sK'!sM$1^Q18f2O2S6!#8}$!#89%i2>1opB112>i2?1r!s1$?Q1T!tB,A!tB0F!tB+3!$IA,aO1S64O1O1S65!tX$!w&&FO1!#L1$!su1!sc%4tO1S66!sV%2>!$:7$!t0$2wO2!s^=!$G3'2FO1S67O1!tH%8!sp%3d!ss1!#sJ$!&bI%69O2!tb?!t#%5M!sS%:O1S6;!to&3!$HQ3!s/$!$HO$O1S6!$$a$!s1$=O1S6>!u9F32O1S6?O1S6@!sa%A!v^&!&_e-!$Iw-!s;-38!t@'!s$3S6B!tK=2|O1S6C!t6%54!sO=39O1S6D!uv&j!#3$%!wg$X!wg?2PO1S6E!xG61!&bt1!s%/}!u=7F!t6?6@O1S6G!tn,!z2'Q3!tnA{O1S6H!tn92}O1S6I!sf<5U!s^635!tv@!xN$J!s^7<!s^<2L!sV66!t6%!sS5S!w3@4Q1`O1S6K!vu'LO2O5!#Dh&!s$5!#75RF!#75%E!#753J!#75%Ip+03Hp+03GO3S6M!sT&!#75,JO1Q6M!#dEJ!tY$!#5q-FQ!#4U-K!#4U%!#5n%Q!#5i1KO1Q!#5_0!#5Z$!#5U5D!w$$0Q!#5-0I!#3J3!sN+!#4~2I!#4~8!sV+!#4d5IO1Q!#4W7!s[+!#4B%!#3i3!sG+!#3L%!~e4!sG+!~];!sG+!~U3I!~U9!sV+E!un6!}u6!sV+!}m3I!}m9!sV+H!t-7I!sV<!}]4I!}]9!t-+J!sV7<!sV<!}U4I!}U6!sS+S!sS7!};D!tE-EQ!{E/J!#<t'N!zW2J!yJ4!s`$6N!zW5J!zW9!sV+!zW6J!zW;!s[+!zW;!sG+!zW;!sG+!zW;!sG+!zW3J!zW9!sV+E!un6!zW6!sV+!zW3J!zW9!sV+H!t-7I!sV<!zW4J!zW9!t-+J!sV7<!sV<!zW4J!zW6!sS+S!sS7!zW@!#8jRJ!#8j%I!#8j3N!#8j%Mp+0!#GT$KO3S6O!sT&!#8j,NO1Q6O!#8jI!u[+GQ!|B/L!|B&!|?2L!{24H!s]0M!|y+P!|Q5M!|Q9!sh$6P!|Q8M!|Q;!s[+!|Q;!sG+!|Q;!sG+!|Q;!sG+!|Q3M!|Q9!sV+E!un6!|Q6!sV+!|Q3M!|Q9!sV+H!t-7I!sV<!|Q4M!|Q9!t-+J!sV7<!sV<!|Q4M!|Q6!sS+S!sS7!|QB!tC-IQ!z,/N!z,+Q!z,5N!z,9!sh$6Q!z,8N!z,;!s[+!z,;!sG+!z,;!sG+!z,;!sG+!z,3N!z,9!sV+E!un6!z,6!sV+!z,3N!z,9!sV+H!t-7I!sV<!z,4N!z,9!t-+J!sV7<!sV<!z,4N!z,6!sS+S!sS7!z,>!#7VRN!#7V%M!#7V3R!#7V%Qp+03Pp+03OO3S6R!sT&!#7V,RO1Q6R!#7VRKQ!{p/P!#7V'!{m3P!{m9L!se0Q!|W+S!|#8Q!|#;!sm$6S!|#=!sG+!|#;!sG+!|#;!sG+!|#3Q!|#9!sV+!|#3Q!|#9!sV+!|#3Q!|#9!sV+H!t-7I!sV<!|#4Q!|#9!t-+J!sV7<!sV<!|#4Q!|#6!sS+S!sS7!|#@!tA-MQ!yS/R!yS+T!yS8R!yS;!sm$6T!yS=!sG+!yS;!sG+!yS;!sG+!yS3R!yS9!sV+!yS3R!yS9!sV+!yS3R!yS9!sV+H!t-7I!sV<!yS4R!yS9!t-+J!sV7<!sV<!yS4R!yS6!sS+S!sS7!yS<!#6RRR!#6R%Q!#6R3V!#6R%Up+03!tH$SO3S6U!sT&!#6R,VO1Q6U!#6RROQ!{>/T!#6R'!{;6T!{;;P!sj0U!|&+V!{M=!sY$6V!{M=!sG+!{M;!sG+!{M3U!{M9!sV+!{M3U!{M9!sV+!{M3U!{M9!sV+H!t-7I!sV<!{M4U!{M9!t-+J!sV7<!sV<!{M4U!{M6!sS+S!sS7!{M>!t?-QQ!xt/V!xt+W!xt=!sY$6W!xt=!sG+!xt;!sG+!xt3V!xt9!sV+!xt3V!xt9!sV+!xt3V!xt9!sV+H!t-7I!sV<!xt4V!xt9!t-+J!sV7<!sV<!xt4V!xt6!sS+S!sS7!xt:!#5ARV!#5A%U!#5A3Z!#5A%Yp+03Xp+03WO3S6X!sT&!#5A,ZO1Q6X!#5ARSQ!z_/X!#5A'!z\;T!sV0Y!{7+Y!zn=!sY$6Y!zn=!sG+!zn3Y!zn9!sV+!zn3Y!zn9!sV+!zn3Y!zn9!sV+H!t-7I!sV<!zn4Y!zn9!t-+J!sV7<!sV<!zn4Y!zn6!sS+S!sS7!zn<!t=-U!xQ0Z!xQ+Z!xQ=!sY$6Z!xQ=!sG+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+!xQ3Z!xQ9!sV+H!t-7I!sV<!xQ4Z!xQ9!t-+J!sV7<!sV<!xQ4Z!xQ6!sS+S!sS7!xQ8!#4?RZ!#4?%Y!#4?3^!#4?%]p+03!t]$[O3S6[!sT&!#4?,^O1Q6[!#4?RW!z<0\!#4?'!z9;X!sV0]!zl+\!zK=!sY$6\!zK5]!zK9!sV+!zK3]!zK9!sV+!zK3]!zK9!sV+H!t-7I!sV<!zK4]!zK9!t-+J!sV7<!sV<!zK4]!zK6!sS+S!sS7!zK:!t;-Y!x-0^!x-+]!x-=!sY$6]!x-5^!x-9!sV+!x-3^!x-9!sV+!x-3^!x-9!sV+H!t-7I!sV<!x-4^!x-9!t-+J!sV7<!sV<!x-4^!x-6!sS+S!sS7!x-6!#3QR^!#3Q%]!#3Q3b!#3Q%ap+03`p+03_O3S6^!sT&!#3Q,bO1Q6^!#3QR[!yq0`!#3Q'!yn;\!sV0a!zI+_!z$5a!z$9!sh$6_!z$5a!z$9!sV+!z$3a!z$9!sV+H!t-7I!sV<!z$4a!z$9!t-+J!sV7<!sV<!z$4a!z$6!sS+S!sS7!z$8!t9-]!wc0b!wc+`!wc5b!wc9!sh$6`!wc5b!wc9!sV+!wc3b!wc9!sV+H!t-7I!sV<!wc4b!wc9!t-+J!sV7<!sV<!wc4b!wc6!sS+S!sS7!wc4!~cSb!~c&a!~c4f!~c&ep+03!sJ$cO3S6a!sT&!~c-fO1Q6a!~cS_!yN0d!~c+!yK3d!yK9`!se0e!z5+b!y]5e!y]9!sh$6b!y]5e!y]9!sV+H!t-7I!sV<!y]4e!y]9!t-+J!sV7<!sV<!y]4e!y]6!sS+S!sS7!y]6!t7-a!w10f!w1+c!w15f!w19!sh$6c!w15f!w19!sV+H!t-7I!sV<!w14f!w19!t-+J!sV7<!sV<!w14f!w16!sS+S!sS7!w12!}fSf!}f&e!}f4j!}f&ip+03!s8$gO3S6!sT'!}f-jO1Q6d!}fSc!xt0h!}f+!xq3h!xq9d!se0i!y[+e!y'5i!y'9!sh$6e!y'5i!y'9!sV'!y'4i!y'9!t-+J!sV7<!sV<!y'4i!y'6!sS+S!sS7!y'4!t5-e!vW0j!vW+f!vW5j!vW9!sh$6f!vW5j!vW9!sV'!vW4j!vW9!t-+J!sV7<!sV<!vW4j!vW6!sS+S!sS7!vW0!|ZS!%pp%3!%pp33!%pp%3mp+03!vy$kO3S6g!sT&!|Z-nO1Q6g!|ZSg!xB0!%ph&!x?5l!x?9h!se0m!y%+h!xQ5m!xQ9!sh$6h!xQ5m!xQ9!sV'!xQ4m!xQ9!sV'!xQ4m!xQ6!sS+S!sS7!xQ2!t3-i!u}0n!u}+i!u}5n!u}9!sh$6i!u}5n!u}9!sV'!u}4n!u}9!sV'!u}4n!u}6!sS+S!sS7!u}-!{NS!%px%3!%px34!%px%41p+040p+03oO3S6j!sT&!{N,42O1Q6j!{NSk!wh/40!{N+!we2!s@$!we6l!se01!xO+k!ww4!sC$!ww6!sh$6k!ww4!sV%<!sV<!ww3!sV$!ww3!sS+S!sS7!ww0!t1-m!uK02!uK+l!uK52!uK9!sh$6l!uK52!uK9!sV'!uK42!uK6!sS+S!sS7!uK+!zBR4!%pv%4!%pv34!%pv%45p+044p+043O3S6m!sT&!zB-6O1Q6m!zBSo!w604!zB'!w344!w3840!se05!wu+n!wE55!wE8!sh%6n!wE55!wE5!sS,S!sS7!wE-!t/-1!tq06!tq+o!tq56!tq9!sh$6o!tq56!tq6!sS+S!sS7!tq&!y6S!%pP%4!%pP34!%pP%49p+048p+047O3S6p!sT&!y6-:O1Q6p!y6R43!v\08!#4R'!vY38!vY94!se09!wC+q!vk59!vk6!se$6q!vk59!vk0!t?-5!t?0:!t?+r!t?5:!t?6!se$6r!t?5:!t?+!x&S!%op%4!%op34!%op%4=p+04<p+04;O3S6s!sT&!x&->O1Q6s!x&S7!v&0<!x&'!v#4<!v#68!sb0=!sb+!v63=!v6+fn!$xg'!t~$1O!s0&!uO&Q!%EA'5P!tD&!x&%!s;&D!s;01!&@}$>!sS,!sH1!t5$?!%VO&!&?-%H!s~63U!s~9!sS+!sH1O!s~0!sT%3f!sQ'!tE2!t3%!sf+!'U/$!sp&2=!s5,!s}-2!tj,j!sG-!tR/!u=2!v@,L!t+-B!s5,Q2b!s}/M!%Yf$!sO-!s5'!%Sw%!sn-!s$9!{HS?!{H&>!{H4C!{H&Bp+04!y`$@O3S6t!sT&!{H-CO1Q6t!{HJ!y]/>!y]7?!y]:?!y]+?!y]-B!y]7?!y]7?!y]:?!x1+?!y]-B!y]7?!y]+B!y]7?!y]+?!y]1!%&J'!s^$!y]6!tR3!u=2!y]2?!y]1?!y]<?!y]1?!y]2?!y]?!w[1@!w[:@!w[+@!w[-C!w[7@!w[7@!w[:!+J#'!sH'O!s~0!w[/!+I0'4C!w[7@!w[+@!w[1@!w[+C!w[9!tR3!u=2!w[2@!w[1@!w[<@!w[1@!w[2@!w[;!~8S!+G]%4!+G]34!+G]%4Fp+04Ep+04DO3S6u!sT&!~8-GO1Q6u!~8Q!x|$B!yF:C!yF+C!yF-F!yF7C!yF7C!yF:!+C-'!sH'O!s~0!yF/!+A/'4F!yF7C!yF+C!yF1C!yF+F!yF9!tR3!u=2!yF2C!yF1C!yF<C!yF1C!yF2C!yF=!wD4D!wD+D!wD-G!wD7D!wD7D!wD:!+=S'!sH'O!s~0!wD/!+<\'4G!wD7D!wD+D!wD1D!wD+G!wD9!tR3!u=2!wD2D!wD1D!wD<D!wD1D!wD2D!wD9!}bS!%~B%4!%~B34!%~B%4Jp+04!tQ$HO3S6v!sT&!}b-KO1Q6v!%&6J!y/1F!y/+F!y/-I!y/7G!y/7G!y/:G!w[+G!y/-J!y/7G!y/+J!y/7G!y/+G!y/1G!y/+J!y/9!tR3!u=2!y/2G!y/1G!y/<G!y/1G!y/2G!y/;!vl1H!vl7H!vl:!+4Q'!sH'!um$K!vl7!+3Z'4K!vl7H!vl+H!vl1H!vl+K!vl9!tR3!u=2!vl2H!vl1H!vl<H!vl1H!vl2H!vl7!|sS!&%c%4!&%c34!&%c%4!vO$Mp+04LO3S6w!sT&!|s-OO1Q6w!#;WO!v@%J!xW7K!xW:!+1S'!sH'!wX$N!xW7!+/T'4N!xW7K!xW+K!xW1K!xW+N!xW9!tR3!th+!xW8K!xW1K!xW<K!xW1K!xW2K!xW9!vU1L!vU:!+,G'!sH'!uV$O!vU7!++P'4O!vU7L!vU+L!vU1L!vU+O!vU9!tR3!th+!vU8L!vU1L!vU<L!vU1L!vU2L!vU5!|+S!&,F%4!&,F34!&,F%4Rp+04Qp+04PO3S6x!sT&!|+-SO1Q6x!|+Q!vJ$N!x@:O!vl+O!x@-R!x@7!+$G'4R!x@7O!x@+O!x@1O!x@+R!x@9!tR3!th+!x@8O!x@1O!x@<O!x@1O!x@2O!x@7!v>4P!tj+P!v>-S!v>7!+#h'4S!v>7P!v>+P!v>1P!v>+S!v>9!tR3!th+!v>8P!v>1P!v><P!v>1P!v>2P!v>3!{VS!&1\%4!&1\34!&1\%4Vp+04!uO$TO3S6y!sT&!{V-WO1Q6y!#BQR!v?%R!vU+R!x%-U!x%7S!x%+V!x%7S!x%+S!x%1S!x%+V!x%9S!tR+S!x%-S!x%:S!x%1S!x%<S!x%1S!x%2S!x%5!uf1T!uf+W!uf7T!uf+T!uf1T!uf+W!uf9T!uf+T!uf-T!uf:T!uf1T!uf<T!uf1T!uf2T!uf1!zgS!'}6%4!'}634!%v}%4Zp+04Yp+04XO3S6z!sT&!zg-[O1Q6z!zgP!wQ%V!wQ+Y!wQ7W!wQ+W!wQ1!&8|'4Z!wQ9W!wQ+W!wQ-W!wQ:W!wQ1W!wQ<W!wQ1W!wQ2W!wQ3!uE1X!uE+X!uE1!&9N'4[!uE9X!uE+X!uE-X!uE:X!uE1X!uE<X!uE1X!uE2X!uE/!ynS!'{g%4!'{g34!'{g%4^p+04]p+04\O3S6{!sT&!yn-_O1Q6!+BLK!w0-Z!w0+Z!w01Z!w0+]!w09[!w0+[!w0-[!w0:[!w01[!w0<[!w01[!w02[!w01!ta1\!ta+\!ta-\!ta:\!ta1\!ta<\!ta1\!ta2\!ta,!xiS!'zD%4!'zD34!'zD%4bp+04ap+04`O3S6|!sT&!xi-cO1Q6|!#CrM!vL'^!vL+^!vL-^!vL:_!vL1_!vL<_!vL1_!vL2_!vL/!t44`!t41`!t4<`!t41`!t42!&>m'!wXS!'x|%4!'x|34!'x|%4fp+04ep+04dO3S6}!sT&!wX-gO1Q6}!}CP!uw+b!uw1b!uw<c!uw1c!uw2!&=A'g03HnS6~!sA,d!sz$!'S^D!'jR@g03IUS70Q!'_v,!'SG92BQ!'5@'DO!'SD'S71!tSb!'W~-bO2S72!tYD!v`$!sS%3!tW,4O5!w:,!v>%!v{%!vq/e!w8%cO!&+u%g03J<S75!sH4!,e#$DO2S76!xK0f!sF/!t$-!&=<%!%c_'000Q4ZQ2gg03JdS77!sQ,hO1f1O3pB0000i2@2Ha!yc$@!sW%!uW'C!sX0!t'012@Q!u'%!u}%8Q76Q73!te'c!tV1S79!t$&!tT%2b!tM,!tG%S7:!tJ1cO2S7;!t>/S7<!}%'GQ4^Q4;Q4_Q4`!s5$aQ1GQ3OO2S7=!s:1=O2S7>Q4cO3O3Q!'Ja;KHS7?!s]$fQ1Gf2O2S7@f1!s5&3O2O4S7A!'D=C!'K2TQ!'K,%!,sf%2S7BQ70Q!zD+S7C!'D@+!snF4!sn+DQ70g03KfS7!'iC&1?O3S7F!']E&8!t$,!'F]P!'KoD70Q7D!'^U,!t6Y!}oE7B!vF+GQ7C!t9/!u2`!vB'S7HO7S7IO8O8!'H]Bi2A4__x!#7?$Ai2B4__x3!s4$BS7J!z|,2Bf!~|%S7KQ2Bf3!{V&L!&8i+4p!sL$f3!#7]/f3O2S7M!sZ&!#7y'7MQ7L!}%1!'Ir-!s+$A!s+$BS7Nf0!~90jO1O2!s2,!#8Y%jO1f5f6f7O6!'OK&C6__sat!#5F$Ci2D!s6%1!s6$Di2E!s6%!'Jy$Ei2F!s6%3!s6$F!s+$9!#9w2d!#9w0dO!,p,&p+01]!&1|'4h!#Dw'h!$45$f!#S_,g03LIS7O!~N$E!#5b'!sa&i!#T30!sM&J!sM-O!sM0!tm$g03MaS7P!sL-!s@,OBS7Q!s@0!#Ud'!sX+Q!sH0N!t08PdS7R!t08RFS7S!t0:!sX'Q!sH0!u:1!#?~$48Q2Bf0!tM&!xV$!#>A-2~!vO,i!#8`$S7T!wU%7TQ4v!#8@+i2G1i!yW$G!t,6O!t,?J!t,0U!t,&U!t,0!t$-!uz,SiS7V!uX,2BQ!s5+!,w<73UKS7W!sW1W!sW@VnS7X!sW1X!sW52=Q3eg03XMS7Y!sT1!s5'!+dt1!s$3!#DmRi!#Dm%h!#Dm3m!#Dm%lp+04k!w=%3S7Z!sT&!#Dm,mO1Q7Z!#UzO!|O/i!zv-k!|O=j!z;-l!{E0!{p&j!{@0!{{&j!|E:j!|E+j!tM-!s~3R!s~7S!s~:!sS'!sH1!t~1!|;7m!|;?l!{4'!,xl%7[!{4;!|66m!|6?!t$+\!t$&\!|6B!{z&j!|11j!{X8!{u&j!|+1!sR;X!sR1X!sR5!|#$!{k&j!{z1j!{zF!yf7k!wf-m!yf7k!yf7k!yf:k!yf+k!yf-m!yf7k!yf7k!yf:k!yf+!t~8!yf7n!yf?m!xd']!vb&]!yfNn!yf?!t$+^!t$&^!yfIk!yf1k!yf?k!yf1k!yf?k!yf1k!yf<k!yf1k!yfB!#6`Rm!#6`%l!#6`25!&RA%50p+04o!w#%3S7_!sT&!#6`+51O1Q7_!#6`V!wa'!yQ+o!{Q7n!{Q7n!{Q:n!{Q+n!{Q,50!{Q7n!{Q7n!{Q:n!{Q+n!t~,!s~,!{Q651!{Q>50!zO'`!xM&`!{QM!t$<J!t$0!-,y%7a!{QIn!{Q1n!{Q?n!{Q1n!{Q?n!{Q1n!{Q<n!{Q1n!{QD!y=1o!y=7o!y=:o!y=+o!y=-1!y=7o!y=7o!y=:o!y=+o!y=-1!y=?2!y=?1!x;'!#Y8%7b!y=N2!y=?!t$+c!t$&c!y=Io!y=1o!y=?o!y=1o!y=?o!y=1o!y=<o!y=1o!y=@!#5fQ51!#5f$50!#5f35!#5f%4p+053!v}%3S7!sT'!#5f,5O1Q7d!$+]O!zS$!~5%Q!{$1!x3%Q!{$452!{$'!sH'!yc$4!{$6!si,!{$-!s~7!sS'!sH1O!s~0!{$75!{$?4!y~'!-8r%7e!{$N5!{$?!t$+!-93%7f!{$H!uN&!{$'!ug$!{$;!sR-W!sR?X!sR1X!sR5!{$-!sO-!s5'!{$@!x~13!x~:3!x~+3!x~-5!x~73!x~73!x~:3!x~+3!x~-5!x~?6!x~?5!w|'g!uz&g!x~N6!x~?!t$+h!t$&h!x~I3!x~13!x~?3!x~13!x~?3!x~13!x~<3!x~13!x~>!#4~R!&lu%5!&lu35!&lu%58p+057!v{%3S7i!sT&!#4~,9O1Q7i!#4~P!zG$5!zi:6!zi+6!zi-8!zi76!zi76!zi:6!zi+6!zi-8!zi?9!zi?8!yg'j!we&j!ziN9!zi?!t$+k!t$&k!ziI6!zi16!zi?6!zi16!zi?6!zi16!zi<6!zi16!zi@!xg47!xg+7!xg-9!xg77!xg77!xg:7!xg+7!xg-9!xg?:!xg?9!we'l!uc&l!xgN:!xg?!t$+m!t$&m!xgI7!xg17!xg?7!xg17!xg?7!xg17!xg<7!xg17!xg<!#4PR!&ug%5!&ug35!&ug%5<p+05;!vy%3S7n!sT&!#4P,=O1Q7n!$?WR!zR%9!zR+9!zR-;!zR7:!zR7:!zR::!zR+:!zR-<!zR?=!zR?<!yP'o!wN&o!zRN=!zR?!t$+p!t$&p!zRI:!zR1:!zR?:!zR1:!zR?:!zR1:!zR<:!zR1:!zR>!x71;!x77;!x7:;!x7+;!x7-=!x7?>!x7?=!w5'q!u3&q!x7N>!x7?!t$+r!t$&r!x7I;!x71;!x7?;!x71;!x7?;!x71;!x7<;!x71;!x7:!#3aR!&~D%5!&~D35!&~D%5@p+05?!vw%3S7s!sT&!#3a,AO1Q7s!#A3P!yM$=!yz7>!yz:>!yz+>!yz-@!yz?A!yz?@!xx't!vv&t!yzNA!yz?!t$+u!t$&u!yzI>!yz1>!yz?>!yz1>!yz?>!yz1>!yz<>!yz1>!yz<!wx1?!wx:?!wx+!%%U,!vY$!wx<B!wx?A!vv'v!tt&v!wxNB!wx?!t$+w!t$&w!wxI?!wx1?!wx??!wx1?!wx??!wx1?!wx<?!wx1?!wx8!~rS!'-x%5!'-x35!'-x%5Dp+05C!vu%3S7x!sT&!~r-EO1Q7!$`^P!yA%A!yc:B!yc+B!yc-D!yc?E!yc?D!xa'y!v_&y!ycNE!yc?!t$+z!t$&z!ycIB!yc1B!yc?B!yc1B!yc?B!yc1B!yc<B!yc1B!yc:!wa4C!wa+!%%x,!vB$!wa<F!wa?E!v_'{!t]&{!waNF!wa?!t$+|!t$&|!waIC!wa1C!wa?C!wa1C!wa?C!wa1C!wa<C!wa1C!wa6!~DSE!~D&D!~D4I!~D&Hp+05G!vs%3S7}!sT&!~D-IO1Q7}!#JsS!yL$E!yL+E!yL-G!yL?I!yL?H!xJ'~!vH&~!yLNI!yL?!t$'80!t$%80!yLIF!yL1F!yL?F!yL1F!yL?F!yL1F!yL<F!yL1F!yL8!w19J!w1?I!v/'!t,&81!w1NJ!w1?!t$+2!t$&2!w1IG!w11G!w1?G!w11G!w1?G!w11G!w1<G!w11G!w14!}USI!}U&H!}U4M!}U&!s'$K!vq%3S83!sT&!}U-MO1Q83!}UK!xt6L!xt?K!wr'4!wr&4!xtNM!xt?L!t$'5!t$&5!xtIJ!xt1J!xt?J!xt1J!xt?J!xt1J!xt<J!xt1J!xt6!v,9N!v,?M!v,'6!v,&6!v,IK!v,1K!v,?K!v,1K!v,?K!v,1K!v,<K!v,1K!v,2!{ySM!{y&L!{y4Q!{y&Pp+05!vo&3S87!sT&!{y-QO1Q87!{yY!t#$P!wp?O!wp'8!wp&8!wpIN!wp1N!wp?N!wp1N!wp?N!wp1N!wp<N!wp1N!wp4!u%4O!u%1O!u%?O!u%1O!u%?O!u%1O!u%<O!u%1O!u%0!yqSQ!yq&P!yq4U!yq&Tp+05Sp+05RO3S89!sT&!yq-UO1Q89!$dsR!v]%Q!vl1Q!vl?R!vl1R!vl?R!vl1R!vl<R!vl1R!vl2!tS4S!tS1S!tS?S!tS1S!tS<S!tS1!-#}+!x?UU!x?&T!x?4Y!x?&!tZ$!u3$VO3S8:!sT&!x?-YO1Q8:!x?T!sz$U!v>1U!v>?V!v>1V!v><V!v>1V!v>0!s}4W!s}1W!s}<W!s}1W!s}+!w;SY!w;&X!w;4!'qM%5\p+05[p+05ZO3S8;!sT&!w;-]O1Q8;!w;T!uY$Y!uh1Y!uh<Z!uh1Z!uh+g06LB!tU$!t|2!sv$p!#XI&@O7!uw$!+:x+5Y!,#@-Q!/[G$2DO2dO3O!+;7$!%j4%5!&Yl&!#LX'!sl7S!sl-S!sl/T!si&!sd?4x!sd,4x!sd/N!sd+S8<!sg>{!sg-{!sg'!sX@}!sX-}!tA-!xD+!u#92<!+Z-8!v$,_!v$-_!t#-!wP%Z!v$A5E!sd,5E!v$/!+In%!wT$3H!sq'!w[@5G!ss-G!/`e$8=O!+EC+!t\DJ!sg-J!sg&>O!+Aj+!sg,!sd7N!sd-N!uB2W!uB'!#A:$!uB+O2!s$5!tm3Z!,#>35^!zb>Z!+wM05^!uk9Z!+pV0!sM%S8?!sP8|O2Q!sA:!+e%-!t:=!+`f:5Z!+U}05[!sh<!+Ox1!uz$!y0%[!y0;Z!+K30!t'>!+G@-!sM,!sJ1!+G@1!tO$!x=%[!x==!#7JR!&\O%5!&\O35!&\O%5ap+05`p+05_O3S8@!sT&!#7J,bO1Q8!+j@U5\!z$5`!z$>]!z$2a!v}9]!z$2!sM$S8A!sP8!z$$!sA9!z$0!t:<!z$<]!z$2^!sh<!z$3a!z$+^!z$;]!z$2!t'=!z$0^!z$6]!z$5a!z$+^!z$?!t:1^!wd2b!ta9^!wd2!sM$S8B!sP8!wd$!sA9!wd0!t:<!wd<^!wd2_!sh<!wd3b!wd+_!wd;^!wd2!t'=!wd0_!wd6^!wd5b!wd+_!wd;!~dS!&\P%5!&\P35!&\P%5ep+05!sJ$cO3S8C!sT&!~d-fO1Q8C!~dV`!yO2d!vL9a!yO2e!yO%D!sP8!yO$!sA9!yO0e!t:;!yO<a!yO2b!sh<!yO3e!yO+b!yO;a!yO2!t'=!yO0b!yO6a!yO5e!yO+b!yO=!t81b!w;2f!w;%E!tb5b!w;&!sA9!w;0f!uL9b!w;=b!w;2c!sh<!w;3f!w;+c!w;;b!w;2!t'=!w;0c!w;6b!w;5f!w;+c!w;9!}bS!&\L%5!&\L35!&\L%5ip+05!s8$gO3S8F!sT&!}b-jO1Q8F!}bVd!x~2h!vJ9e!,-m0!+J$%!sM7!y/0!sM<!y/<e!y/2f!sh<!y/3i!y/+f!y/;e!y/2!t'=!y/0f!y/6e!y/5i!y/+f!y/;!t61f!vs2!,Mr85f!vs2!sM<!vs<f!vs2g!sh<!vs3j!vs+g!vs;f!vs2!t'=!vs0g!vs6f!vs5j!vs+g!vs7!|zS!&\l%5!&\l35!&\l%5mp+05!w-$kO3S8G!sT&!|z-nO1Q8G!|zVh!x^2l!vH9!,MB15m!sM;!x^<i!x^2j!sh<!x^3m!x^+j!x^;i!x^2!t'=!x^0j!x^6i!x^5m!x^+j!x^9!t41!,Mc15!,Mc85!,Mc<5j!vJ2k!sh<!vJ3n!vJ+k!vJ;j!vJ2!t'=!vJ0k!vJ6j!vJ5n!vJ+k!vJ5!|$S!&]F%5!&]F36!&]F%61p+060p+05oO3S8H!sT&!|$,62O1Q8H!|$Vl!x516!,O@85!,N+<5m!x52n!sh<!x5261!x5+n!x5;m!x52!t'=!x50n!x56m!x54!tO$!x5%n!x57!t21!,NM<5n!uy2o!tt9n!uy52!uy+o!uy;n!uy2!t'=!uy0o!uy6n!uy52!uy+o!uy3!{-R6!&^2%6!&^236!&^2%65p+064p+063O3S8I!sT&!{--6O1Q8I!{-U60!wd<61!wd162!v_861!wd55!wd'!sZ$2!s\:!wd/!t'>!wd/!sM,!sJ1!wd35!wd'!tO,!z]:62!u\23!tW92!u\56!u\+3!u\;2!u\2!t'=!u\03!u\62!u\56!u\+3!u\1!z@S!&_<%6!&_<36!&_<%69p+068p+067O3S8J!sT&!z@-:O1Q8J!z@V4!wG2!,VN865!wG59!wG+6!wG;5!wG26!t'<!wG06!wG65!wG59!wG+6!wG3!t-16!u35:!u3+7!u3;6!u327!u396!u327!u366!u35:!u3+7!u3/!yRS!&`d%6!&`d36!&`d%6=p+06<p+06;O3S8K!sT&!yR->O1Q8K!yRV8!vv5<!vv+9!vv;9!vv2!,U`869!vv2:!vv69!vv5=!vv+:!vv1!t+1:!tS2;!tS9:!tS2;!tS6:!tS5>!tS+;!tS,!xIS!,R7%6!,R736!,R7%6Ap+06@p+06?O3S8!x]%!xI0BO1Q8L!xIV<!v>2=!v>9=!v>2>!v>6=!v>5A!v>+>!v>/!t&1>!t&2?!t&6>!t&5B!t&+?!z@,!w@Q!,RU%6!,RU36!,RU%6Ep+06Dp+06CO3S8M!sT&!w@-FO1Q8M!w@V@!um2A!um6A!um5E!um+B!um,!-6#/!sI$!0qQ/!s;+JO3!000,H!u6'3_O3O1p+06?!sB41IO3S8N!-]3&IQ1G!si+f0!sa'B0123S8O!se'!0\%0!+\++O1S8PQ1_Q6=O1S8QO3g03Z0S8RQ1GQ8P!ws%p-0f0g03ZLS8Sg03ZiS8T!s;$Q2gQ8SQ8Si2H1pn0112H0003100!-'x'S8UQ8S!sB$30003001012H!s'$i2I1e!t|$IQ20Q8Qf0O6Q!t3$[NQ8Sf0O2S8Vi2J2H!%ay$J!sT$9!vU-I!uk&e!vD&G!-FR,=!-Hw,!vb-JO3S8W!vb'JQ!vG0!+^<052O1S8X!vO/YQ8QO3Q!vB&Y!vB-!v&$T!s1B!vQ$!vI;Z!sB2!vG'00!s?D!v{4!vv6Q8V!vd:J!vdC!-I09!z}2E!z}+Q1EQ8NQ8W!sI3GO!->a%!{H$@!sB5I!-eR+!{E3!s^&!{E&[!sb&8PQ54!wX,P!wX;U!zj%!ve\54!veDI!tq&!ve'H!zK@G!~c'!zH,!uJ+Y!uJ0!y|4Z!t~iJ!t~C!xeIF!xB+g06M]p+06C!#s[$6HO1Q2p!#_0$!s3%\!s0&O2!uz$Q2q!s7&p+05GO6!&y|'6CQ2>!sm-1_!+i:$8\O2Q3>g06NoS8]!vh&O5Q1!$<&&3_!uF,O2Q2=!s5,g05eMS8^!#@+'!$9H&!so%!&VD'!s5+!$9H%S8_!sU,2!-Q`%!sU,!s5+Q2L!t%43i!sR1i!t%1!sR1b!sR1b!sR;2Mg06PMS8`!u-1!s5'!,BX,!sW-QkS8a!sW1!s5'!$@g5g06SJS8!ta1!s5+!sW/!-\d'Z!sC+!-Cl,S!s>,!wU%!sM-_!#J[,!tE,TiS8c!tE1c!uO@VHS8d!sW1d!sW@WgS8e!sW1e!sW@YFS8f!sW1f!vY@ZdS8g!sW1g!t0@\BS8h!sW1h!sW@]bS8!yr1!s5+!sW9_BS8j!sW1j!sW4g05SNS8kp-0g06`aS8l!sJ'!$SM,3@O!{}$mQ2gQ2gi2K1xi2L3ofsn0112K!#6`&L0!%z=%!sx'bBS8n!sx'!sf'!sZ:!u2-cdS8o!u21o!uc@eES8p!sW1p!sW@fgS8q!sW1q!sW@hFS8r!sW1r!sW@idS8s!sW1s!sW@kCS8t!sW1t!sW@laS8u!sW-=Q!s5+!wy&!,9F$n?S8vQ30!sB+:!s0+A!se'!#K>'Gg06oXS8w!sJ'1!/''-!tL%3e!/2Q$!tx,!s5+!#4j7716S8x!uQ1x!uQ6!tM%72SS8y!sv+!#3b%1!$Zw/!%dX%Cp+06IO1O2S8z!sm'!tC$!$[&&!sH$J!$[&&!$tL%8!$tL:!#;2'!#40+2MO3O1S8|!t%&!#3@$IO1!sJ&!/v;'!#42$!s?2!t1'Q1TQ8|!#4Y+!sf3!tD&e!t|&!sL&JO!0S&'!sm&!to&Bg05R<S8}O1g060^S8~!t~'4lQ8}O1!#Bv$!s|%z!&'V%!#70$!tf%!1+{'!s$c!y%,!#<5$!0%^'!s5+!y%&p+03B!sT'!#=K&!$eT%=!s5,Q!#=F;K!t$1K!z'8!#=4%!sR+!s5+!#=C<!sR,i!s~;!#=C'!sR,b!tR>!#=/$!t~,!s5'!}}6!#=&%!sR,!s5'!$Vz68!tR1!s5+!#=4<K!#=49!sj&=!sM/!#=45!zb&!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!sR8j!sR1j!sR58kp-0Q!#<Z$K!#;`D!sU&n!sUJ!tX,o!tX1o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#;l+Q!#;g'K!#;g'K!#;g'K!#;g/Q!#;b$K!#;bA!ti+!s5+!#317x!u=1x!u=6!tC%y!sl+!#;XCLO1O2S9!/S,'!t9%!#;X-!$tN&9!tF&91!#;XHK!#;X+9!t%'!}s%L!#:p'!&u['!~`%!s?2!#;X-9!#3/,!sf3!#;X-M!#;X'M!#;X;Q8}O1Q!#;N$K!#;N790!#;N/!t\%!#;No!xp+!#:@$!&w,'!s5+!#:O<!sR+!s5+!#:O<!sR,i!s~;!#:O'!sR,b!tR>!#:@$!t~,!s5'!#:O<!sR,!s5'!#:O<!sR,b!sR6!#:O0L!#:O9!yk+!sM-!#:O<!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!#:O<!sR,j!sR5!#:O-L!#:OPL!#:OS!tX,o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#:O6L!#:O'L!#:O'L!#:O6L!#:OA!ti+!s5+!#:O<!u=,x!u=6!#:O,L!#:OGMO1O2S9!#y>'!t9%!#:O-N!#:O&!%4$%94!#:OHL!#:O,5!t%&!#9K,c!tL+Q!#:O'!s?2!#:O/5!#3/+!sf3!#:O-N!#:O'N!#:OGL!#:O83!#:O/!t\%!#:Oi!xk,!#:;$!0A/'!s5+!xk&!$wY'!sQ+N!sQ1N!#:u>!%'x'!s5+!#:u<!sR,!s5'!#:u<!sR,b!sR;2!#:u&!sR+!s5+!#:u<!sR,!s5'!#:u<!sR,b!sR6!#:u0O!#:u9!'2}+!sM,!#:u<!t@,c!u@?d!sR1d!sR?e!sR1e!sR?f!sR1f!v@?g!sR1g!s~?h!sR1h!sR?!y@1!s5+!#:u<!sR,j!sR5!#:u-O!#:uPO!#:uS!tX,o!u+?p!sR1p!sR?q!sR1q!sR?r!sR1r!sR?s!sR1s!sR?t!sR1t!sR?u!sR-=!s5,!#:u6O!#:u'O!#:u'O!#:u6O!#:uA!ti+!s5+!#:u<!u=,x!u=6!#:u,O!#:uGPO1O2S96!sh'!t9%!#:u-Q!#:u&7!tF%97!#:uHO!#:u,8!t%&!}s%P!#:5'!'<I'!~`%!s?2!#:u/8!#3/+!sf3!#:u-Q!#:u'Q!#:uGO!#:u86!#:u/!t\%!#:uif!#~p$!/84$!/2q+11!#zv$!/8%0!#{j$:!sL=Q8_g0741!#cR-MO2g03`VS99!v:'!sC/3S9:Q3BQ9!%w+$!sK2J!sK+;!sK$;O!-&>R6!'Pf%6!'Pf$S9<!$5S-!'Pi%6Np+06Mp+06LO3S9=!sW&!$5S,OO1Q9=!%ZeO!#eM,!u9$>g074Q!tg+!t=%!sI$!t=$!v3$p+06!$%6$p+06!{Y$Df0O;!ul+g049<S9?Q4Bp-0g0763S9@Q3!--R%!s|/!$9x'!v13L!v1&K!v1&A!sC'!1{h&!$1c5!,jM+!1|d5O2S9B!sx,!~E$g077QS9!~6%f0f2!#=c'3\Q5LQ3If0!sb'DQ!,wR,6!'FR'!s0$!sN&!#4u'0Q1wf0!$/H$O!s=,1Q3F!s='N!#5K-3H!t9+S9E!$CP%M!#5o03U!sJ-F!'/f$!sJ4S!sJ-!0P8%!sJ4f!sJ-H!'=;$!sJ'!sG%g!sG-I!0;Z$!sG%!}S7!x',9<!wi+!,rd$?g078oS9JO2S9!yV%!wA,Q1Fg07:DS9Lf0!zt$g07;_S9!y3$OQ9=f!$Dr&8Si2M1ai2N2w1i2O2rci2P1wn1!#=9'2112M12N1112N2012O12Pi2Q2R!#3B$QO!$D6,!zW'Q!zR%9=!zA:!%Q^%6!%Q^$S9N!zA-!ya%L!uF-!y\%Q!y\,!yH2Q!yH+Q!yHBP!yH9!y_-GQ!y<+!'Zq1!y0+!s>3!x|'!s>3!xp'N!xp-!xd+N!xdF!}O,1Q!xT%K!xT0Q!xO$!~W%!uu$!#4v$O3S9OO3Q!x^%PQ9O!x^-!xHC!xB%!#6dR!,K5%6!,K5$S9P!#6d-!,K8%6Q!t]$!w6&S9Q!sW&!#6d,RO1Q9!-i`K!z,4!t5%P!v,,O3S9R!zA:!'YI%6!'YI&!z>2N!z>4S!z><!'O1'!s0$!z>?R!z>9Q!z>8P!z>:P!z>:P!z>:P!z>7P!z>FP!z>4M!z>69Q!z&+RQ9Q!z&N!#3+&QO2!x9%O1Q4N!s1'f0!#B,$!s@'!xR/Rp!yf+O3O2f0O3!sN%!sW;T!wd$!wI&!sW/p-0f1!y78T!y7&S!{:&S!v++7!y:&S!y:4Xf0!27,&!y:2!'Kk'!s0$!y:?W!y:9V!y:8U!y::U!y::U!y::U!y:7U!y:E!vN-!'ZR%6!'ZR$S9T!vN+6!yT&!s@%O3S9U!yW/!wh%V!t@$p+06TO3S9V!yk+WQ9Vf6O3S9W!ynK!#4lQ!,;4%6!,;4$S9XQ1gO3S9Y!#4o%!,;:%6Yp+06X!tb$O3S9Z!sZ&!#4o,ZO1Q9!&}}Gi2R2H!'1{$Ri2S2HN!s2$Sf1!'4p%9L!{2;!tP%!u/$O3O2S9[g04:YS9\Q4B!tF$!-G#$!}}'X!wO+9!zw&U!zw4Zf1!2>8&!#C%-!#Ce%!{00!'Ok'!s0$!sK&!{011!zq%Y!{02!s=&X!z@/!#B~$!t6$!{9&W!za1!#B{$!sG&U!sG7S!sG-S!sG7f!sG-f!sG-!sD%g!sD-g!sD+!{]9!ynQ!,4c%6!,4c$S9]!yn&^!yn&!,4i%6]p+06\p+06[O3S9_!sZ&!yn-^O1Q9!&u3GS9`!yk%S9a!yh%!s+$Pf0Q9L!yk3[Q!yJ$Q4J!yK&!sZ'f0!x8$1Q1!#7%59_O2!s_+Q1L!tc&3!z51!u~-!'Ws%6Z!#<Y0>!zL&Z!zL4_Q1Lf!uc$O3S9b!2By$!zX0Q9bO1S9c!z\4!-d0'!s0$9c!zX1!s]$!vo%!zY0!s>+]!zZ29c!zV+\!zV4!sC%U!sC7S!sC&S!sC7f!sC&f!sC-!zJ'!s@%g!s@+O!#6}J!-iF%6!-iF$S9d!w-+?!w-&[!w-4`Q1Lf4f3f2O3S9ef?!w-6eO1S9f!w-4!-f['!s0$9f!w-3e!vn%_!w-3e!wF4!w-%!%?{'6]!w-5f!w-+]!w-5f!w-+]!w-5f!w-+]!w-2f!w-+]!w-9!~LS!-g{%6!-g{,S9g!~I&!-g~%6cp+06bp+06aO3S9h!sW&!~I-dO1Q9h!#G&J!tS3!%Wb%6!%Wb$S9i!xt+A!xt&]!xt4cQ1R!2JC$!xi11RO1S9j!xi4c!xi+cO1Q9j!xi21R!xQ%b!xi2!s>'a!xi3!%;h'6`!xi5j!xi+`!xi5j!xi+`!xi5j!xi+`!xi2j!xi+`!xi;!v:'dQ1SfC!v:6SO1S9k!v:4d!v:+!x6$k!v:3S!uz%c!v:3S!vR4!v:%k!v:+a!v:5k!v:+a!v:5k!v:+a!v:5k!v:+a!v:2k!v:+a!v:7!{{S!-l]%6!-l]$S9l!#P#-!-l`%6!t=$!t\$eO3S9m!sW&!{{-hO1Q9!+dqJ!x$%fQ1Lf:f9f8O3!2Ny$!x02mO1S9n!x04g!x0+gO1Q9n!x03m!wp%f!x03!s>&e!x03!%;&'6d!x05n!x0+d!x05n!x0+d!x05n!x0+d!x02n!x0+d!x09!u~2nO1S9o!u~4!'Na'!wC%o!u~3n!uf%g!u~3n!v>4!u~%o!u~+e!u~5o!u~+e!u~5o!u~+e!u~5o!u~+e!u~2o!u~+e!u~5!{-S!-q5%6!-q536!-q5%6kp+06jp+06iO3S9p!sT&!{'-lO1Q9!+ffJ!wi0Lf>f=f<O3!#H]5k!wn+!}q$IQ1pO1S9q!wv3p!w^%j!wv3!s>&i!wv3q!wv+h!wv5q!wv+h!wv5q!wv+h!wv5q!wv+h!wv2q!wv+h!wv7!ui-l!ui+l!ui&qO1S9r!ui3q!uQ%k!ui3q!v%4!ui%r!ui+i!ui5r!ui+i!ui5r!ui+i!ui5r!ui+i!ui2r!ui+i!ui3!z_S!-u]%6!-u]37!#Sg&op+06np+06mO3S9s!sT&!z_,70O1Q9!&bDJ!wT+n!wT+n!wT&LfBfAf@!zm$!wY2s!wA%n!wY3!s>&m!wY23I!sA$S9t!wa+l!wa5t!wa+l!wa5t!wa+l!wa5t!wa+l!wa2t!wa+l!wa5!uH/t!u0%o!uH3t!u`4!uH+tO1S9u!uH+m!uH5u!uH+m!uH5u!uH+m!uH5u!uH+m!uH2u!uH+m!uH1!z%R7!-yi%6!-yi37!-yi%73p+072p+071O3S9v!sT&!z%-4O1Q9!+R-N!w3%LfFfEfD!${%%71!w;3LfGfFfEO3S9w!sI4!wF'9wO1S9x!wF'70!wF5x!wF'!sC4S!sC&S!sC7f!sC&f!sC-!wF+x!wF'!s@%!yf5!u9$26!u-%2!u-526O1S9y!u-+1!u-5y!u-+1!u-5y!u-+1!u-5y!u-+1!u-2y!u-+1!u-/!yLS4!yL%73!yL48!yL&7p+076p+075O3S9z!sT&!yL-8O1Q9!+5@N!y+'JfIfH!yL'4!vy68O1S9{!vy+4!vy5{!vy+4!vy5{!vy+4!vy5{!vy+4!vy2{!vy+4!vy1!tl29O1S9|!tl+5!tl5|!tl+5!tl5|!tl+5!tl5|!tl+5!tl2|!tl+5!tl,!xeS8!xe&7!xe4<!xe&;p+07:p+079O3S9}!sT&!xe-<O1Q9!1BEQ!#6h$LfNfMfL!#Ao$!v\&7!v\4!sP%OfNf!$2A%~!vl+8!vl5~!vl+8!vl5~!vl+8!vl2~!vl+8!vl/!tU4PfOfN!tU$:0!tU+9!tU4!sC%S!sC7f!sC&f!sC-!tU'!s@%g!s@+!xAW<!xA&;!#O:$:1!xD/@!xD&?p+07>p+07=O3S:2!sW&!xD-@O1Q:2!xDQ!vC'RfQfP!xD'!v@$;!v@4!sP%SfRfQ!vm%3!vP+<!vP53!vP+<!vP23!vP+<!vP,!t64TfSfR!t6%4!t6+=!t654!t6+=!t624!t6+!s@$!w^U@!w^&?!|y4D!w[&Cp+07Bp+07AO3S:5!sT&!w[-DO1Q:5!w[Q!uy'VfUfT!w['!uv$?!uv4!sP%WfVfU!vK%6!v-+@!v-26!v-+!2Cu%!so6XfWfV!so%7!so+A!so27!so+!s@&!vuQD!vu&C!vu4H!vu&Gp+07Fp+07EO3S:8!sT&!vu-HO1Q:8!vuQ!uZ'ZfYfX!vu'!uW$C!uW1!sM%[fZfY!sM'g!x:&!%:_%0!tt$Q1!t&$!#sY57H!u=,!w0$!#lL-0f\f[!#lL%9!yX$!s=$1f]f\O3fi!vpU!-aC%7!-aC37!-aC%7Mp+07!s0$KO3S:9!sT&!vp-NO1Q:!&UaGi2T2HJpB112T!#oD$i2U2s!$4+$U!v05:8!uw1!v9$f[fZ!uz0!&qx%7H!v<%fh!w1&1!s;$Q11!w1;J!sd$!sL$O3S::!t;5Jf0f]!t;0L!s@&Kf1f^O3fk!w:U!$=K%7K!w:4P!t'&O!vu$p+07MO3S:;!sT&!w:-PO1Q:!&PGG!w41V2c!w4%V!v3;!v-%p+07G!z>3!sE,f\!v30K!vo0f]O3fjO3fM!#QP'7L!#QP&7LO!vW$Q!$J3'5Pf_!#YA&!s8&D!s8,!|i%2>!sM&!sB-!v>&1!sr/3H!sr33U!sr6!sM%!sB-O!sr0!~T'!sK$!t62!#`A%!s`$Q3S!sg&2=!s2&!sq-!#`o+2j!sD'!t@+!tw/!un,Lf!+H++!s2$!+DK5!sI-!s2$!+38'!s?%!s$9!zaS!$=k%7!&hK37!&hK%7Pp!zf+O3S:<!sT&!za-QO1Q:<!#_JL!xy%a!xy4b!xy7b!xy%b!xy-P!xy4b!xy4b!xy7b!w_%b!xy-P!xy4b!xy+P!xy4!sg$S!sg&!xy%b!xy+P!xy6!t@0!tw/!xy/b!xy-!+JF8!sI-!s2$!xy,b!xy?!vz-c!vz7c!vz%c!vz-Q!vz4c!vz4c!vz7!#},$!sB'O!sr0!vz+c!vz+Q!vz4!#}Q$!sg&!vz%!#uK'!sU$!vz3!t@0!tw/!vz/!+Mt+!s2$!vz7!sI,!s2$!vz,c!vz;!|sS!&kM%7!&kM37!&kM%7Tp+07Sp+07RO3S:=!sT&!|s-UO1Q:=!|sQDfe!xe7f!xe%f!xe-T!xe4f!xe4f!xe7!#~d$!sB'O!sr0!xe+f!xe+T!xe4!$#0$f!0{&+!s2$!sq-!xe3!t@0!tw/!xe/f!xe-f!xe9!sI,!s2$!xe,f!xe=!vf1g!vf%!+?F,7U!vf4g!vf4g!vf7g!uL%!+?0,7!+nx3!sK$!t62!vf+!sg$S!3+>&=!s2&!sq-!vf3!t@0!tw/!vf/g!vf-g!vf9!sI,!s2$!vf,g!vf9!|KS!&oY%7!&oY37!&oY%7Xp+07Wp+07VO3S:>!sT&!|K-YO1Q:!0RTN!xQ'i!xQ%!+<y,7W!xQ4j!xQ4j!xQ7!$&4$f!+;F,7X!xQ4j!xQ+X!xQ4!$&X$!sg&!xQ%j!xQ+X!xQ6!t@0!tw/!xQ/j!xQ-j!xQ9!sI,!s2$!xQ,j!xQ;!v<-k!v<4k!v<7!$&6$f!+7t,7Y!v<4k!v<+!+pK3!sg%S!32a&=!s2&!sq-!v<3!t@0!tw/!v</k!v<-k!v<9!sI,!s2$!v<,k!v<7!{eS!&t'%7!&t'37!&t'%7\p+07[p+07ZO3S:?!sT&!{e-]O1Q:?!#92O3Hfm!x#4n!x#7!$&,$f!+4J,7!$<&3!sK$!x#%\!x#4!$&Q$!sg&!x#%!#u5'7\!x#6!t@0!tP%!x#5n!x#-n!x#9!sI,!s2$!x#,n!x#9!v$-o!v$7!$&/$f!+15,7!$:|3!sK$!v$%]!v$4!$&S$!sg&!v$%o!v$+!+qt5!t@1!tP%!v$5o!v$-o!v$9!sI,!s2$!v$,o!v$5!{#S]!{#&\!{#4a!{#&`p+07_p+07^O3S:@!sT&!{#-aO1Q:@!{#QUfq!wk7!$#9$fr!wk-!$9~3!38O$N!sB1!wk'!$#]$!sg&!wk%r!wk+`!wk6!t@0!tP%!wk5r!wk-r!wk9!sI,!s2$!wk,r!wk7!ul1s!tR%s!ul-!$9X3!393$N!sB1!ul'!sg$S!sg&!ul%s!ul+a!ul6!t@0!tP%!ul5s!ul-s!ul9!sI,!s2$!ul,s!ul3!zWSa!zW&`!zW4e!zW&!sE$cp+07bO3S:A!sT&!zW-eO1Q:A!#??R3Hf!$#S$fu!wW-c!wW4v!wW+d!wW4v!wW%v!wW-v!wW+d!wW6!sW$U!sW&3H!s/&!wW2v!wW-v!wW9!sI,!s2$!wW,v!wW5!uB-w!uB+e!uB4w!uB%w!uB-w!uB+e!uB6!sW$U!sW&3H!s/&!uB2w!uB-w!uB9!sI,!s2$!uB,w!uB1!yqSe!yq&d!yq4i!yq&!s3$gp+07fO3S:B!sT&!yq-iO1Q:B!#i5Qfy!w,+g!w,4z!w,%z!w,-z!w,+h!w,6!sW$U!sW&3H!s/&!w,2z!w,-z!w,9!sI,!s2$!w,,z!w,3!t|-!#}u$f{!t|-{!t|+i!t|6!#~k$!sW&3H!s/&!t|2{!t|-{!t|9!sI,!s2$!t|,{!t|/!y%S!+b/%7!+b/37!+b/%7!xd$kp+07jO3S:C!sT&!y%-mO1Q:!&tIK!vg'}!vg%}!vg-}!vg+k!vg6!#|x$f~!vg'~!vg7~!vg-~!vg9!sI,!s2$!vg,~!vg1!tI,p!39$32!$##$1!,lS91!,lS01!,lS;1!,lS01!,lS11!,lS,!xHS!+Wo%7!+Wo38!+Wo%80p+07op+07nO3S:D!sT&!xH,81O1Q:D!#@oM!vL'B!vL+B!vL-B!vL:!,iY01!,iY;1!,iY01!,iY11!,iY,!t46!,fI01!,fI;1!,fI01!,fI1!36V-!wXP8!+Ma%8!+Ma38!+Ma%84p+083p+082O3S:E!sT&!wX-5O1Q:E!|zP!uw+F!uw1F!uw<!,c901G!uw2!,c9'Q!,1m,!2n'$bQ71Q!,-m/!s>&!sv%!sl/!%st%!,+>'Q78Q79Q7:Q7<Q!,-t,!2e\%!,-i0!2_>+2!,,d/1!%O^/!t#&!,,6-!sL%!%QI%!,,=-!,-^:!2^h$S:F!s{-12@Q7JQ7Nf0Q:F!sN,!vN&N!+{g2!+{=$!+{3$i2W!+{C$!+~d$Wi2X!s6%!+~n$X!+{S7!2r7+!s5+!%I1&47!#vD&g07=5S:G!y@&6O!~F'5!yq'1IO3S:H!${i,!{$R!&YC%8!&YC38!&YC%89p+088p+087O!{/$5f!#xrG012Mg03jKS:I!t8$!u/0!{z%!u9%p+081p+07ifkfcfgQ4Ng03kcS:J!'cq$84!vK$4NQ:J!'[0$!s8,1G!+;'$!s81Q!s84R!s84S!s84V!s84W!s833h!sJ4X!s84Y!s8+OFQ1Up!w-$:H!u^$O3g05b^S:Kp+087!w'&!v;-O3S:L!s=31JO3S:Mp+082p+07ff_!#Bi&gQ3IQ:M!$+I%!s3$LO1O1O3eO6!3T:$87Q!sb&!tL$d6S:Np!xD+!tN1!s5+1Kp!#K[%!2?_%!ux'!sx%!v2/Z!s84b!s8+p+06[!s=%g05fhS:O!&#F$87O1!s0,O2O2fa!1kM&gp!#5o%!zt%2=Q3e!1Qj$Bf0!%JP%S:!%3U$3p+06O!sZ%1KO1f`O6p+06K!tZ'i!tZ0COD!3W'$8!$E0%!uh/O3O2g07>W!|-+!{d-p+0!sW$1!xM%p+08!{o&f]fzp+04np+082f~O@!}=R1\!$kF$8!$A?38!$A?%8;p+08:p+01OO3S:!{G$7Q!~z+<O1Q:QO2!}PE!tiS]!ti&!+F;38!+F;%8<!tn'1PO3S:!|x$8!ti,=O1Q:R!tiE!#4iR!&`Z%8!&`Z38!&`Z%8=!tl,!#4i$9!td,>!#6K'!sL+1QO3!v`G!%8m$!v\I_!v\&:!ts4?!tM&>!tR'1RO3S:S!sT%!tv+?O1Q:S!te?!tXJ`!tX&!$Bw$!s@'f3Q!4ED'!ti+!$C,%8?!tn'1SO3S:T!se%!ti+@O1Q:TO2f3!ti9!x?S!&`P%8!&`P38!&`P%8A!tE$!v5%!x?$=!t\,B!x?+!sL+1UO3S:UO2S:V!xEI!vbBb!vb&=!vb15!vb6BQ:U!tp&Vf5!tJ3!t5Ac!t5&>!t516Q1ff2!t51!-BI%8B!uo'1VO3S:W!se%!v;+CO1Q:WO2f6f2!tX/!wiS!&`y%8!&`y38!&`y%8Ep+08D!tB%!wi$A!tT,F!wi+!sL+1YO3S:XO2S:Y!wiI!vQ9e!vQ&@!vQ18Q1ff4!vQ1!+;K%!ts&p!2bz%:Z!se%!t{+EO1Q:ZO2f8f4!td%!tG8f!tG&A!tG19!4O5%1O2f5!tN1FQ:X!v7&Yf9f5f1O7!wNS!05d%8!05d$S:[!wQ/!$;_%8Ip+08Hp+08GO3S:\!sW%!uW+J!wT+!sO+1]O3O2S:]!wQI!v&3h!v&&C!v&1;!v&&3O2f7!v&1!$A_%!tt&p!2_7%:^p+08D!ty,IO1Q:^O2f<f8f4O7g05ZPS:_!vRP!+'X%8!+'X38!+'X%8!s'$K!v:%!zz$H!tQ,M!vL+!sL+1`!#8~Ff=Q:_!tnGH!tn&G!v\1?!#3c5!#DN&!tz%!v@%!u#$G!u#,L!u#+!sL+1_!u#$?!u#9f9!tw$!tn<!-9`%8F!tn1>Q1ff:!tn1!$B\%!ti&!uS$!tn%F!tn,K!tn+!sL+1^!tn$>f:!tn/f5g03g>S:`!tb&:[!tK+=!yq&5O2f!#>F$S:a!{o-!{[+]f=f9f5!yQ%jS:b!so1p+01j!z|&!0?H%:a!~y$f1O6g07@=!uF2p!zo&!|F&!t51g04I!vf$!#Xt$!'iZ'8GO1p+01@O4f0O=O4!s$%i2Y5HPOST!ug$Yi2Z4Hms!uu%Z!ws$2n21!&`^$10!1ui1!vC&1!%df/!sL$!%FD$!sL-1!sLH2!sL?212Ii2[3HX!,O1$[i2\4HRC!s4%\i2]3HM!s3%!'c:/!#Qs683O3O3g07A[!sK,p!#P44!#RL,p+01Zf[p-0Q!1w%mg045gS:c!sB7f3O6S:d!,U^G!,Y}':eO7S:f!,WpC!2?KE!1~/':g!,WTB:gQ:eO7!,Vz'Mf0f2Q4QQ4RO!#WB$!,W-7^4__p!$NA$^!vw&1Tf1!#N&%b!#N&$hQ2=Q3\f1!#\J'3\f2!#NP$2!sL$S:iO!#ZD/pB!,VN'^!$>%+Lp!3It'!s2+f3f|!tp&7f1O;O6i2_7Rhold6!s=%_i2`5!s7$!tv$`i2a5Rbits!s5$a!zp+!|2:i2b5Routp!s5$b!sUEc4!sU$B012c!{u7!sT1d3Rin!s3$d!sSEe3Rpl!s3$e!sSEf4Rlf!s4%f!sTEg4Rpt!s4%g!sTEh3Rnh!s3$h!sSEi4Rhv!s4%i!sTEj4Rnx!s4%j!sT?2!#3z&!#5P$Sf]fC!sV$8!s<0\fEfYfQO8!#A]Q7!#:Q%7!-M337KQ::!s@&!#o^,KO1Q:!+,HGei2k4Ere!y:%ki2l3E!xr&l!yuEm4E!yu'm!sTEn5Elef!sU%n!sUEo4Ep!t'&o!wqEp2Ec!s2$p!sREq2E!}#%q!sREr3RI!#3[$r!sSEs3Hb!,d&$s!sSC!s+$T!syEt4Hm!$`U%t!sT'1!sT9R!s+$Si2u2r!sX%u!s+$V!s+$U!x{&3i2v3w_si2w3w_ci2x3w_rn0112G01013112v12w12x!s^$Pi2y1u!sF$y01010!t%%M!t[%!%Yx=Up!%b1'!#\~$4@KS:jQ4Bf0O2S:!%3x%!%]}-1Q!%]i$W!#p7'!{p$!%b40Kp!%b41!sb%!'PM&!%[:$!tO$O3S:l!%^a'XQ:lf7!$n2U6!1?q%6!1?q36!ub'[p+06Zp!%Zm$S:m!sT&!}I,6\O1Q:!4&]K!um%!%]&/!um$U!um4!#qW%!tK&!t|$O3S:n!um+[Q:n!4tE&!s['6!tY$!sG&\Q:m!4ru$!v4F9d!uu/!1=[%6_p+06^p!%Uq$S:o!tF%!uu/`O1Q:!4teK!ts$8Q9_!$h>$9!#JF%!t1&!vm%3S:p!z<8:oO2Q!yt$!uV%!$;<%6`!tx,O3S:qf@O3S:r!x{S!$4t%6!$4t$S:s!v/$S:t!v2&!$4z%6!sK$!%R$$O3S:u!sZ&!v2-eO1Q:u!$h8I!~C$!%]@$012N!um6pO2Q!|m$!s1$!uu+`Q:of?!vg&!sX&!sM&qO2S:v!#q%I!uW-!uC&!#pNLQ!#RA@!%UW,!%UC&!tp%9h!#QNE@!#QNH6!-2Q%6^!#O^0B!#QN46!-2b%!%W&%!uc$O3S:w!se%!v\&wO2fB!tj9p!|e%!#Q<3!%Vh/1fp!%Vh/!tH$!+/c%!tC&!u,$O3S:!u7$]!tH'xO2fA!s8$!#^B/9JQ!#Pj'!un-!$D>%6!$D>$S:y!tR+@!#3\%\!tR1aQ:q!u8&vf@!s0%9JO7S:zf6!t1$FQ1GQ9JQ9JO3!&-E$CC!s`'g07DXQ:q!s`&O6S:{g05^_S:|!sJ%!%-5$:qO1O1S:}Q:}!sP$!sU%5S:~!#q6'9JO2Q:`Q:{Q:~!tH$U!to0!#5_%X!s;'O2S;0!'#$$]HS;1Q1w!t6$S;2Q;2O2S;3Q:rO2S;4!#pT$TQ:`Q;0Q;4p+06L!s4$3Q:rg07F5Q;2O1f0!#R:$g064:S;5!t9&!u%%O3O4O4Q:ze!#Ra&!~?0aO1Q:qO3g07GT!s:,p!#4;0Q:qfDf1O7O6i2z3HL!#<O$!2}a$Sf9f0f8O!2EL$9!#AlB!s+$!#>f+0!#>f>!s+$Nf0!#tM$!#6H7lO2g07I>!%pA-8SQ8SQ9`f0n!t,'!s}6!s+$O!tW&10112M01!%t8'P1112P21!%t8$!2|Q$pB2!sd$212M!sv-Q!#AY6!#Tt0{5Hlas!#DX${!uF$3BQ9>O1!#5I-!$vk,g04<6S;6!xa$g07J[S;7!x~%Kg07L7S;8g07MXS;9p+06Jg03]1S;:!'LC%JO1g03]QS;;!#Ob$6JO!2`p$S;<O2!vR$O9S;=Q2j!sG-!sB$1O2!$x+$!$$uM9N!#<b-QQ9R!u0$!$$MN7PP!&fo+f3O!&Ay%g05l\S;>Q5UQ2K!&g9,!&E7%!&gY+!'=z&!&T8+1!'@h+Q2Kf0Q2cO!4t^%!'@p%g07R0!sX,f1!$/o52YO2S;?!$/k+2Y!$/d+ZO!#T7/S;@!-5h0Y!$/Q2S;A!$/T0!sh/!sF$BQ1!2Qi~!2Qi,g07SGS;CQ1GQ!-3R+3Q2GO1O3S;DO2!2Q~1!#Z8D;!-2|6!-2eU!td&FO2Q70!tQ-7H!-57$!2SFB:PQ1TQ2BQ3dQ2cO1f!$1z$f!$1r$S;E!w=0;f!xt'RO1f9O!2SN'212C!s+$D!s+$!$3N%O3Q!zP2M!zP+S;Ff0O6!z8/Q;F!z9/g04KYS;Gg04L:S;Hg04MHS;I!'Bq%Jg04NTS;J!~L&4O^S;K!w$$^!sv$!+D>%!&JE$vO2!s>'T!s;+!s6%N!s61!#8'$!s6,!'dD$L!sV,[!sF1!%R3$!sF,!%Q~$!s6,!#3p$!s6-L!sV2S!t-2W!tN2P!sF2K!&^X,5VO2S;LQ4:!y7$!%,G$!s$9g04P;S;M!s0$QHS;!un$M!sp%2g04R[S;OO4S;PO3S;Qg07Sjg04YOS;R!4b}/!s%b3RO1S;SO1S;TO1S;UO1S;VO1S;WO1S;XO1S;YO1S;ZO1S;[O1S;\O1S;]O1S;^O1S;_O1S;`O1S;aO1S;bO1S;cO1S;dO1S;eO1S;fO1S;gO1S;hO1S;iO1S;jO1S;kO1S;lQ8\Q3>Q!uOJ!s[%mO1S;nO1S;oO1S;pO1S;qO1S;rO1S;sO1S;tO1S;uO1S;vO1S;wO1S;xO1S;yO4S;zQ4^Q!{-$Seg03b_S;{g07U8g04XAS;|Q2bg05<gQ5UQ;y!|4%}g04UeS;~Q2MO1O4S<0Q4:Q;HO1O3S<1g07Uj!{y'Q!'Kl'OO1Q!'Kd%!yE-;Lf6!#Bo%!y]02CQ2Dg062BS<2Q2Sg042`S<3!4hX$<4O!$K9&8Q1ZQ4<Q1CO1S<5Q<!'LY$FQ1BQ<5O1g07W:!t\&K!']5$g04[OS<6Q!}`%LQ!}[8P!}[7P!}[2P!}[2P!}[2M!}[2P!}[2M!}[2M!}[2M!}[2M!}[2M!}[2P!}[2M!}[5!&[&&!}XGQ;MO3Q!}N%!#4C%2Q!}I$<7Q;lO2!x@$O1Q3>O4g07X@Q<5f0!25#'Gg07Xbf0O1Q<6Q<7!yZ%3O2i2|2b!#^f$|O2eQ!#6B+Q;PQ;zO4eQ;GQ;HQ;QQ!yv,f!'Sd,<6!sQ$}O2!s1'!zO&2O3O1!sy3<0O4eg04\Y!s{%O2O6O6g04]:S<8!sP/!{x$Q;zQ<1O3O4S<9eQ<9g04^!t^%!s}'KQ<7O3!sU&<0!s^,!{r+O3S<:f0O4Q!t0+KQ<7Q<:O4S<;eQ<;!#L`&!'dt&MQ4sO2S<<!zh$!zI'!0jc'<!%L>/!s[-wO2S<>!s[$T!sX&!}D%?!sS6yO2S<@!sS$N!sS+S<AO3S<B!sV6|O2S<CQ!sG%D!sG6~O2S<EQ!+-y'!tL+F!sS550O2S<GQ55O3S<H!sG6CO2S<IQ!'xM'N!st'J!sS6FO2S<!~6&!|r&Q!#y@&!&qo$!sb%L!sb6HO2S<M!'mg+!t7+N!sS6KO2S<O!'iz+!sS+P!sS6OO2S<Q!'j'/QO!'j'&!td-RQ2gO2S<SO2S<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2f`Q:`Q<?Q<[f\!s1$BQ<ZfX!s1$DQ<YfT!s1$FQ<XfP!s1$HQ<WfL!s1$JQ<VfH!s1$LQ<UfD!s1$NQ<Tf@!s1$PQ<Sf<!s1$RQ2gf;Q2!#Q[%!s$3!um,!zl%!#6N'M!#6N/<=Q!#6?-Q!#6?1Q!#6?1Q!#6?1N!#6?1Q!#6?1N!#6?1N!#6?1N!#6?1N!#6?1N!#6?1Q!#6?1N!#6?4P!#6?YO!sc%!#6?&\Q;RQ;jO1S<]!'z42!~%%<6Q<\Q;l!sD4@!sD-RQ;mO1S<^O2O1S<_!sO0CQ!s72E!s`1nO1S<`!t-4G!sL-~Q54O1S<a!sL4I!sr1oO1S<b!sL4K!sL+g04_[S<c!sT$pO1!s-$qO1O2S<d!s^4M!t+1sO1S<e!sL4O!sL1tO1S<f!sL4Q!sL,!tM&v!tM&w!tM%g!sY&2g!#?>'!s$0S<heQ<heg04`iQ<\!{M%4^Q5|Q1Gg04b7S<iO2S<jQ!1UU$<iQ2DQ<]O4Q4^Q!s=0SQ;l!s=54xQ<^!s=6{!s=9}Q<`!s=5!-eg&<a!tF6_Q<b!s=55EQ<d!s=6GQ<e!s=6JQ<f!s=6NQ<gO4Q4:Q<j!{x;S<kO3S<leQ<lQ:`Q!$ZK'!#;-'!0x>'<mO2S<nQ2BQ<m!&iC6!s%~!s%]4!56U1!s$CS<!|B$p!sPE!s$?S<qO1S<rO2S<s!$fA1!#6r$R!{K%tQ2B!s8,Q!sX%uO2S<v!s[1N!s[-w!s[$N!s[1xO2S<y!s[0!#7d$!s[&zQ2B!s8,!#]T$<{O2S<|!s[0!#81$O!s[%}Q2B!s8,Q1_Q!v=%~O2S=0O2S=1!tu1[!t@,=!#Zu$[!tu0=3O2S=4!s[0!#9'$!t@%=5Q2B!s8,Q!t8%6O2S=7!s[1U!s[-8!s[$U!s[19O2S=:!uR1I!s[-;!$bc'!uR'15Q<!#hs$=<O2S==O2S=>!sh1L!sh-?!$gA'!sh$2bO2S=@O2S=A!tz1S!s[-B!tz$S!tz1CO2S=D!vi1W!vi-E!vi$W!vi1FO2S=G!tm1P!t8-H!tm$P!t81IO2S=J!t81!#<3&Q!#V%&=KO2S=LQ2BQ=K!xd$pO1S=MO2S=NO2S=O!#AZ$=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=!sq$WO2S=XO2S=YO2S=ZO2S=[!#lT$<nQ<sg0456S=\!{7-2!sn$]Q<w!tp'!s7$^!t~,!sR%T!sR&!#al1=_Q=\!'w]%SO!'7R$S=`!sd'!s>'O2!s8'!sF$a!t+-!sI$U!sa&!t+3b!#cP&!vi$c!#cP,I!#cP+J!s\3d!#cP0I!#cP3=e!#cP0J!#cP1=f!$ma&!vz$g!$m],U!tF+!x+%h!tI1i!$mM0U!tI5j!tI0!sk%k!tL1l!ul'mO2S=m!ul-m!ul,n!ul3n!ul1m!tI5o!ul1n!ul3p!x:$Ap!&^W%!wr%q!sU'!s>'O2Q!x/0!s>$\!x/:rQ=\!#bP2Z!#bP+=s!#c[$=t!sw&=sO2Q7;!t,,!sb2\!|E+uO2S=v!$o6%!tC1w!$rg-6Y!}X%x!$rj16!,8-'2!$qp/6!/0Z%!sy1y!$rm46\!$rm4S=z!$rp:6\!s~2!sU${!xY'_O2S=|!xY-_!tk,`!t\3}!xY1_!tU5~!tU1`!tF2>!$v60;?Q;@Q;AQ;BQ=\!w1&c!w1'>1!sm&!s>+O2Q=k!wj,!s>%e!sV+!v\3>3!yo$T!sL'!yo$>4!sg'!s>'!yo3!s>$g!yo9>5!vW&!'2q$!sd$S>6!v^,!s>%f!xR4!s>%g!xR6>7!vt0!sO%h!xR6>8!xR6!sU+!xR4>9!$Jhq!3I`Bb<S>:Q1GQ!s+%!3r^+!#CC?!5o,-!#B=/>;O2!sk&4vO2S><O3!s{0!+I=$S>=O2S>>O3S>?!#q30:d!#pa-!-|1Cg04cES>@!s7$jQ><O3S>AO!-~a+!#pP>!s+$!$K%+!wj$>Q2>Q>;!#cT$!tu%Bf0!1jt%!x3&jf!#HI%>C!x-0!$Jz+!#qK$!#5E$iO1!5rD2!s>,L!#p>%S>DO2S>E!sB,p+06IO!-yv$7i2}:!-zN$62!u:&}i2~!s:,!$~E$~i30!s:,7pB2130i31!s:,8!s:$1i32!s:,9!s:$2i33!s:+30!s:$3i34!s:,1!s:$4i35!s:,2!s:$5i36!s:,!u&$36i37!s:,!wD$37i38!s:,!u>$38i39!s:,!u>$39i3:!s:,!u>%:i3;!s:,!u>%;i3<!s:,!u>%<i3=!s:+4!u>%=i3>!s:,!u>%>i3?!s:,!u>%?i3@!s:,!u>%@i3A!s:,!u>%Ai3B!s:,!u>%Bi3C!s:,!u>%CQ=]Q=_Q=`Q=bQ=cQ=dQ=eQ=fQ=gQ=iQ=jQ=lQ=mQ=nQ=oQ=pQ=qQ=rQ=tQ=wQ=xQ=yQ=zQ={Q=|Q=}Q=~Q!#74=>1Q>3Q>4Q>5Q>6Q>7Q>8Q>9p-0!#3[r:d!/-sX!$W<$!#|r-!#on$>!/-/&Q!$XB94O6S>G!#|]0!t8?>AQ70!#4#%<rO2S>H!~rPi3D4__p2pB013D!v`,1T!'%u$!$W1$JO2f!%3l$2BQ>C!t8$!~m5pB113Df0Q>DQ2=Q>!~v-O2!~N3!$Vs%!s+$}!s+$~!y`$!{-%!zx%!zj%!z\%!zN%!z@%!z2%!|<%!|-%!{x%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CO4Q:`Q<vQ=[!s/$tQ<u!{6~!{6O!#;h~!#;h/Q4G!$&w/S>IQ:dO7S>J!zG,m!yjIS>K!#9a,B!47b&>Lf1O2S>MQ4p!yS5S>N!#9E+!#xl&iO!5o_&!#9M0T!#9M-S>O!#9P%PO2S>Q!sE,p+06G!#9P&p!z$~!z$K!#5|~!#5|~!#5|x!#Bh%j!/He&VO2S>RO3S>SQ70Q!#6&'S>TQ!#5j$S>U!#AiIj!sh$!#5b&S>V!#AYI!#5];Q2>f0!tr&W!zN$S>X!#5k$S>Y!$3Q$!#7#$Z!#5p>P!#HF&T!#5p,!zn1!#5p~!#5pXyQ=Z!s/$wQ<x!{&~!{&LQ>KQ!#361N!~q+!6:V6!sC+S!#E]'[O2S>\!sB,p+06H!#33~!#33~!#33~!#33~!#33\RO2O3!#3,/Q!#An1!~Rl!yg'!#A9%!~?A[!~?'N!~?-!yz1!~?~!~?Z|Q=Y!s/$zQ<{!#A1~!#A1~!#A1?m!#Sv1!#@YK]!#@Y+48f1O2!#@L9!$vg%!#oF$iO1!44M$!s5+p!+pP$p!#3d~!#3d~!#3dz!#3as!#>TA4HQ!4:0'!#YvKjQ70!47e,!#YcPf1!3wV%a!#MW%f!#uR$!#YE7!#Yn$!yL+!yX~!yXe!#3B$=1Q=!$3,$}Q=0p+02=!#:W~!#:WP!s%8Q!$WS%!s%@!/bX8RO2!s71QO2S>!sK2>O2S>`Q4cO3S>aO3S>b!/bq%S>c!t#&!s/K!/cI&!$%f,>d!|7+!/cQ$!/cW%!/j+$f<!s<0!sB3!/cn$;O2S>eO4f<!sA'O4S>f!sb+!sV'5!sV&7O2S>gO4S>hO4O4f1!t26!s`16!s`&:O2S>iO4f3!t8,!tD/!t}9!sa$9O2S>j!u&+<O2O4f4!u#/kf2!uW:8O2S>l!$9J&S>m!/fPw!/mi$i!xc$4O2S>n!#?p&!%3D_!/cw$F!sr4!tZK14Q33!#li$o!#4a'O8S>p!tfBg04K5S>q!#B{UoQ!45J-O6S>r!u{`>n!sw$!uF'!,-`$S>s!#O6't!t,C!u=Xs!u=4u!u=D?!yPa6K!47H+>v!#aM:>O6S>wO7S>x!vva!#Gl$!tH$2GO2S>yQ4jO3!w4,2OO2S>z!{0m>y!srK!vhc7!vh+!ve;?O6S>{O7S>|!t\~!t\$1`!t\D@O6S>}O7S>~!t\Z!t#:AO6S?0!s[RBO6S?1!s[RCO6S?2!z2Bz!$g/1!/s1}70!{,']!|e,?3!u5;DO6S?4!t\~!t\&36!t\-5!t\;EO6!tYy!#yq%!v7%E!tY-6!tY;F!tY1!#GDE!#n@$~!t'+!/vH$S?!s/&O8S?!s/&!/vbF!s+$A!s+$Bi3E4__x4pB013Ei3F4__x5!s4$Fi3G4__x!s\$3Gi3H4__x7!s4$Hi3I4__x8!s4$Ii3J4__x9!s4$Ji3K5__x10!s5$Ki3L!s5$1!s5$Li3M!s5$!#o|$!$x&$!#U}%i3N4__p3!s4$Ni3O4__p!ti%Oi3P4__p!ti%Pi3Q4__p!ti%Qi3R4__p!ti%Ri3S4__p!ti%Si3T4__p!ti%T!#F8b2=Q2Mf:O2S?9!$2S'f=O2S?:!$'a/?;!#^`$f<!+<2$8S!s?'<!s?'f;O3S?=Q?<!$<['f<O2S?>f@O2S?!,@|&2>f<!%Tx$O3Q?:Q1TQ?:!6{y&?:fF!s0$fHQ1TfIQ1TfJQ2Bf=!%rn%O!&%,&B!tx+@!6q{&?@!6oL,>Bf=O2fP!#M]$=!z,$!uI/!s+AS?A!sSJ!#NP&!/|;%pB113E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$Mp!#[_,!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$TS?Bf0Q>EQ>\Q>Q!w9$X!&<\$!#Ov$S?C!#cx&W!#Vh&!sE-!#hg$?D!#\s&W!s_-E!#d\,\!sb+P!sb1!4\C/!sC+!+BC%!xZ%\!s;/!$J9+!t?$!su0=!sg/!6rb3!#RA,!#e~'!t%,!$+]&!y6'S?FQ2=!$2o+!$8&$?GQ!$F?'!&eZ&S?H!$;%5h!$;e+?I!$;e$?JQ?I!sE/!sm+!$EI$fO1!t>/!vQ,!#gt+!#t6+!s:,!$-q'!$K<$fO1f=fJfKfLp!45P&Pp+02Xp+051p!,M5&Fp!+=5&Hp+06IORp!#U@~!#U@V4Q=W!s/$2Q=3!#lu~!#lu][!wl+Op!{{2K!#4r'!sC/S?LQ!3XM&!x/%!&$2$?MO2!su,p+06E!#m3~!#m3~!#m3~!#:HX!#YT'>b!#Xg$?N!s:&!s/9!#XU0S?O!#XQ7!#VB46O2S?Pf:!#Vo,!s2:S?Q!#W}E:Q>j!#Ws0S?Rf:!sL5gO4!t-$!sq5>lf:Q>i!#Wr1?Sf2!u&&5O2S?T!$j+%!#W]A!#SlD!#Qw[!#QB<<O6O7S?U!#MX~Q1GQ2FO2S?V!#M[A=O6S?W!#Pl~!#Pl$14Q!3t$%!#Gc&XQ>w!tF~!tF'<O2S?!0Lf&S?ZQ>{!tD\>}!#J^X!#vz&?V!#vr2?0!#O4]?3Q?1!sd]5Q?2!sd]6Q!#O`/>V!#Kd-!#KlTpB013E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kp!#yl-B013N!s+$O!s+$P!s+$Q!s+$R!s+$Sp!#J5bFQ1Gf9!#I[2[Q?[!#IL+9O2S?\!#IS$]!s=,7O2f>!#HX%9f@!s0+!7J-$fD!#<h'f6f:!#{m&E!#IG0:O2S?^fG!sc&^!7Ay%!#IG%:O2fK!#IG$:!$>V0!s+Y!#I2_!#H~T!#H{-?M!#F[&[!#?E,_Q?FQ!#F#$!#?K+5VO2Q?HQ?J!#EW7!#EM7!#@0+!#EM?!tK+fJ!#EI+4;!#ED0Ep!#ED1Mp!#ED~!#EDV7Q=V!s/$5Q=6p+025!#s^~!#s^~!#s^-!#qt9!s+/?T!#p01!#p<4!#qb5<!#?[%!#qU?>lf6Q!#qFG>kf2!s=,O4O4S?`!#?uC!#mxB!#@?Ft!#@ad!#jChj!0Xz,<!~&%a!#jH$!#<}'!t5`!#=|$?a!srJ!#i%D!#gm[!#gR<!#g7<!#ftB?Y!#ft>!#aM&S?bO8S?c!#<b~!#<b&3L!s+$!#`]/!s+$!#<n~!s%+?;Q?<Q!#_2$!#^v-5f<!#^v&!#]5~!#]5kd!#;8/LQ?KQ!#;%'!#:o$!#YK9!$z|$!#:|b!$|G$!#YK6Dp+02H!#;,A!#YK~!#YKX:Q=U!s/$8Q=9p+021!#;,~!#;,~!#;,9!#9,~!#9,~!#9,Y?a!#|?'!#8u4!#5?~!#5?jQ!#hP0!~APH!~AhU!~A@L!~A~!~Ay>Q=T!s/$;Q=!$:{~!$:{KQ>]Q!$EG$!%2^&!'Pl-!s6&O2O2!sD,p!4wW$pB!$EV~!$EV~!$EV~!$EVm7H!#|fV=<!#|f,!$E4SB!%o1%S?e!$E7&=<!$E7?!y,+!y932!$E7~!$E7YAQ=S!s/$?Q=@!}5~!}5U?H!|},p+0!7tj$!|o~!|o~!|o~!|oW!&N@,:e!{yP:hQ7K!{a?!#5v+!x'~!x'c!{a&DQ=R!s/$BQ=!#s9~!#s9`Q!#D}C!$Md1!$MH2PO2!110-S?f!#sB&!s/J!$M=4!$M:?;!#YQ6gf;!#YQ$;!#YE,;!s`4?P!#ZDC!sS'5!#st3!t&8!#[#1;Q>e!#sd0!#Zh-S?g!#s_G!#Ha~!#HaM!#tK<?WO7S?h!sgZ!#<H@!#[=$aO2S?i!%630!#rPG!#[;Ei!#[;~!#[;I3Q?0O7S?j!sg[5Q?1O7S?k!sg[6Q?2O7S?l!sg,mO8!s$9!#MC~!#M=K!#4lX?\Q7;Q?>!#Ze-S?m!#qO%;!#qO2!7J'%!8A]%?oQ?n!#qG+;O2f?O2S?!7?j%f;f5O2fAO2Q?>Q1TQ?>!$;~'>!$;~%!#q>%<O2S?qfH!sD&q!81h'=Q>B!sD%rfL!so$!#\wI!#]C~!#]C,!#]=H!#Qk/!#q$$=!%Ve%f!$2-1!#]>]!#QqA!t='!#Qq3<!#]45!#Ql-NpB!$2y~!$2y~!$2y~!$2y5!#>oM!$2b-?O!#=m;!s+/?T!#<R1!#<^@!#=n+!#>9E!#qWE!sS'6!#>9B!#=]~!#=]t!#=>[>w!#RcC4H!#_O+!#_Q-b!#94~!#94WB!#_K+i3U5__p!$PN%U!{Uc?mQ?nQ!#8y$?pQ1TfAQ2=f5f9!$&i&?>fC!s0+E!$'D$G!$Mj,2Bf<!$Me1?q!8B'&?q!8?8&?rfO!#Uz$<!$MTQ!#8w~!#8wP!s+$!#o6%!s+$U!#cv=2=!#8_-!#8,&!#9:C!#d,^!#9:?!#d$>Qp!#Q6~!#Q6VGQ=Q!s/$EQ=F!$Ih~!$IhV?D!s+$CQ!4{,&!wO%ZO2S?s!$|Z$!$R]&p+06F!$I5~!$I5~!$I5~!$I56!#4ZA!#Tz17=Q>a!#Tg't!#=G&!s/8!#TU0!#=b1!$HO3?Rf:Q>h!$Gn,!$GL$!#<4&!$GG~!$GG-!$Fh[?XQ!$Ep]?Z!$E6^>{!#SAW!$/a2|O2S?u!$C{2!#TCW!$%g$XO2S?vQ4HQ?u!#TC'}!$m&H!#RHD!#R%D!#Qb,!$Cx6!$Cv~!$CvK!}NY!$CW$!$CC$?\!$C<'\!$C<%fB!#PX&>!#?>$!8V//Xf9O2fC!$eb29O2S?w!#?V%Q?w!$CK&!#Q%$9O2f!%y$$f9!$CA`!$C;~!$C;/!#>h/sQ?E!#{]/!#>IK!$a8I!#9v'!$Bi-!$a&>Kp!#>@~!#>@VJQ=P!s/$HQ=Ip+02A!$-]~!$-]~!$-]9!%2:D!$@d~!$@d~!$@d:>y!$-]$!%'k4?!#`@~!#`@1!$-]\!$9x0CQ?D!}~3!$lE:D!~3g!$m3'!$lE8T!$lE~!$lEwOQ2g!s/$LQ=NQ5pQ!&5N'5VO2S?xg03\JS?y!&5{/!~M0!#x/3!#C&$!|h,!#jqA!%oS11=O1O3S?!z_,!zH9Q=h!2&6&!s+$!&jy%O3S?{O3g07Y_!u=%Q=Mg07ZDQ=LQ?xQ?{O3!u6m?zQ!2+I'=MO!2+FF!t`$O2!u385O4!&R<;!#Fs%!&:Z,g04chS?|!&RD%N!&RD0mQ!&RD-RO!&RD0!s6,!&AL+!&RD-!&lj,[!sF1!&@,+!&RD-!&kR,I!s62L!sV2S!t-2W!tN2P!sF1=KQ!&R5Q!sg$Q!&R5&?}Q;jO2S?!0h0%?~Q<r!#@y&!$rt'?|Q?}Q;kO2S@!'sy$Q@0!sO>mO2S@!&/1%@1!sO>nO2S@!%uT%@2!6]p-!sO2oO2S@3!sO&3!%/u$!sO8pO2S@!-SJ%@4!tI>qO2S@!0_s%@5!sx>rO2S@!0]=%@6!sO>sO2S@!-@v%@7!$4%$!sO8tO2S@!0YE%@8!+,u,!sO3uO2S@9!sO&9!tI>vO2S@:!sO&:!ul>wO2S@;!sO&;!sx>xO2S@<!sO&<!}u%2!&Sw;!s$%S@=eQ@=eg04e2Q?}Q4^Q5|g04fAS@>Q1GO2S@?Q5}Q!s4$Q;jQ<rO4S@@Q4^Q!s@0k!s@&A!s@4m!s@&B!s@4nQ3]O4S@C!s@4oQ<~O4S@D!s@4p!st&E!s@4q!sZ&F!s@4r!s@&G!s@4sQ=<O4S@H!s@4tQ2bO4S@I!s@4u!st&J!s@4v!tj&K!s@4w!sZ&L!s@4xQ=MO4S@MQ4:Q@?O1S@N!~x?S@OO2S@PeQ@PQ20Q2geQ2geg04f`!#68%O!&p~8SO!&p~5S!#6G1S!#6G1S!#6G1P!#6G1S!#6G1P!#6G1P!#6G1P!#6G1P!#6G1P!#6G1S!#6G1!sF-!%/6&RO!&aeXQ!sc%!#6V$Q@NO2S@QeQ@QQ:`g04goS@R!&ml%O!vx&P!vx9T!vx7T!vx2T!vx2T!vx2Q!vx2T!vx2Q!vx2Q!vx2Q!vx2Q!vx2Q!vx2T!vx2Q!vx5S!vxZR!sc%!#:P%@SQ5}g04i=S@TQ4Og04jIS@UQ;lQ2SQ2LO3S@VQ;{O4S@WO4S@XQ1TQ!wC-!sh$Q!sc$Q!s^+8\O3S@YQ4PO4S@ZO4S@[Q2gO2Q!&Q6'!&Pb&S@\!#6&%!s>+O2Q!&Q:4VO!&Q:7@]!&Q:+!&PW&S@!sd+!s>'!&E52!s>$WO!&E57@_!#P~H\!&Lm1S@!&RY'!s>'!&ME7^!tE:aQ=\Q!&LD%S@b!s]&=v!&M'@^O!'8c'!&L}5@c!&L}/[O1O2S@d!&L}2!2T}'2!&K}0!+e@%!sy1e!&L}5^!&GQ5@f!&L};^O!&GQ4@g!#TYG!&Ki'!&K9'@h!t0&!s>+!&Ki7g!vG+!uE1i!&Kf+!&K6&S@j!sd'!s>'!x8/>O!sj3k!&KW/!sU$S@l!&KW2h!w+4!s>%i!w+7m!&KW5j!w+7n!&KW;j!w+7o!$P\r>I!s@<TQ:dO7O7S@!#X&,!#fSV!%Z@$!#g['rO3S@q!#Lo%S@r!#h;J!#gB$LO2O3Q!%cC-!&JxT>L!s+$Xf!w$$S@s!#Cy+2>f!#50&tO2S@u!s>$!s;$L!}[5!$Ip-!&8G1kO!&Jn-@v!s=,p!&Ji$S@w!#O?,!#sq~!#sqF!uw-Q<6Q@SQ;lO2S@x!v'&yO2S@z!v'%Q@x!v+/eg04kUS@{Q@SQ@VO2eQ4Op-0g04l`S@|!#9U&WO3g04m=S@}!#9v,g04nGS@~!sL-SA0O4Q!sv%A0O2n!/\Y'0101eQ@XeQ:`Q@[!#W:%!u2/!#>`+!u-$A!%JB%!s@08\!u2+!sb'S!s;$SA2Q!7K%%4ndSA3!tv+22QA1O!'2K$Q4PO3SA4O2Q@\Q@]Q@^Q!#9lI@`Q@aQ@bQ@cQ@dQ@eQ@fQ!#69I@hQ@iQ@jQ@kQ@lQ@mQ@nQ!~o^!~4E!}QR!v`%5!}Ta!}B%!},-!ws-!},5Q!|R~!|RU:`QA2QA4!#^$arQ4HQA5!#[hBA!#[`'g04od!zi+A1Q3>!zX~!zX~!zX&!&ID,@r!&/iIA6!t=&>MQ@u!y@5SA7!&I04kO!&I0-@vO2!#7L3p!yu~!yuR!xA~!xAN!xD]!&G<I!#3\$@qQ?vO3SA8!#3T0!&;sMSA!&>X,>Y!#:Z&tQ2XO!+a~-!y=/pB1!s`$:f0Q@v!#Ct&!y&'!y65!tQ%!y6~!y6Mg0519g051dSA;Q2!97g%3>!#;G$!2nn'XO2SA<g052>SA=!#Xz%A;Q<3Q2=g052c!sb+!sZ'!'Kj$!-|f&2Q3>Q2X!'L$&!sv$>O<!#5KaTQ4HQ?v!#5KC<!#5K&O4Q1@!#=U&!~/'U!#>6'?!5S7$f0O2SA@!#I/$A@Q2>QA?Q!'MZ&p+05Hf1g053E!sq3!#Qh&SAA!sq&1O2SABO2SAC!st$B!st$A!st$SADO2SA!$%:%!sG22X!t=%SAFg053lQACQAE!sL31G!+1@%KQ2XO1SAGO2SAHO2g054USAIQACO1QA=!wS$!%Cq$!sY-B!s=&AIQ2!'g|$2O1i3V1y!{t$!+$;$KQA!t@$!x&%ABO2QADQAHg0553Q!#{I42>!t2/!s19!sJ$!x2$!+_k%5!/z4%g056<Q2>!t[&4O2i3W1m!t]$Wi3X1n!s1$XQAAQAA!tb'AO2Q<4QA!se$`!z^&!s%%<3Q<3!tT:@>!sg&<3f0O!'f%&K!zj&A>O<OBO<O6f0O4QAF!#Wp+W!xV&!#Dq&!s;'!#Wm7Y!#Wm7!#Wj+X!#Ik'!s^%!s;'!#Wg7Z!#VH7!#WdP_!t?2!s;'!#Wa7a!t?:!&}}3_!#Ss'SAJ!'a<%!sq$AJ!#Wu@a!#U+&AKO!#Wx6!#Wu/!3&w$!#Wr1_!#Wr9`!#Sl4!#Wo5a!+q]L6a!#Sf4!#WiPh!#`R&!t&%!s;+!#Wf7j!#Wf7!#Wc+j!x72!s;'!&|H7l!x79!#Wl-j!v{1!s;%k!#Wi9l!v{B!sL%m!v{H!sR+!v{4!#3+%!#8u1!$Bk%@f1!$n>,AL!#WuY!#9[?@qQ!2wL-!sSA!2{A$A8!$V34!#XRWj!tI0SAM!tLG>S!#M[PA!#6&&!#:i%f!5`F$SAN!'m`,>QAN!#=M%OO!#Ra'f1!+H=,>f!#G>$SAPO!#N66Af0!#;Z%I!#AI'nO1f!&i=~!&i=Si3Y3Hx!tG%YO2i3Z2HxpB013Z!#8j$O8!$%^,!#X&-!#Uv1!#Uk&Q!#Uf0@yO1g057EQ2jQ8!4qj$O1!#Uu%O2O2eQ!#X7/Q@YO4!#Xi%Q!#Xd+ZO3!sN3~!sB-SAQ!#XZ+Q!#XZ5[e!$+7%g057e!sn/!'Nb$!sq$O2SARQ@WQ4^QARQ@ZQ4:QAR!#n6$SASO4SATeQATg0594p,2fxQ1\g05:FSAUQ;VQ4^Q4OQ;{!}v$OO1O3SA!s<$1BQ<iO1g07Z_Q;yO1Q4:!s;'!sM%WQ<kQ@OQA!#p;$Q!#rA1!5<|&Q!#rA-!s;$!#rA,!s6,!#rA$!s6,!#rA$!$-4,[!sF1!#rA$!$,l,U!s61!#rA$!s6-L!sV2S!t-2W!tN2P!sF2!#8@&T!#rAMSAXQ;M!#rB%!t?$TO2Q;OQ!86k&6PQ1eg05;XQ;~!'20,!7G>1!0H\-4!'238O1SAYO1SAZQ4^Q<iQ;R!#Id$!s4%<a!s/']!sF,3=!sF+;RQ3>!s40O!s40P!s40Q!s4,l!s~'d!sF,;T!tF,`!s='!uU+!u@'8XO1SA[!u5,\O1SA!tm'<^!sv-X!tL/;Y!s40Z!s40[!tH,!sg&g07[jQ<fQ;~Q2!:A3$SA!#@2$!s],^!sk0_!s40`!sy,b!s=-b!s='g07]8g07^FSA_Q<eQ;|Q3\Q<f!#iH$!s`%g!s`-e!t,0f!s40g!s40h!s40iO!};$!}8$3!s$aSA`Q4^g05>5SAag05?A!#xs%3>QA]O4Q4:QAa!~G%bQ2xQ;x!tZ%@?Q!$-J'!$-9'!$-$'!$,o'!$,^'!$,M'!$,<'!$,''!$+r'!$+a'!$+P'!$+?'!$+-'@MQ!$+712yQ=<O4!s=4!#RD%!sB8z!s=83=!s=9>!s=9O!s=9P!s=9Q!s=9R!s=8;S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=%!$4:@!s$c!tD$TQ@V!s/'YQ4:Q@T!~G%cO3Q4:!#?D%@TO2O1QAcQ!#?W$!s%%<iQ1GO2SAdQ@>O2SAeQ<iO2SAfQ5}Q!s4$!s/$dQ@>Q5}!sV%Q;lQ8\O4!#pu$;yO!#3e$fO1O3O9SAgQ<:Q4NQ5|g05@MSAhQ4<!'yh$2SA!sw%!s9+Q!sU$O4SAjO2Q1FQAig05A\Q1\Q!#@b%PQAVQAWg05BcQ1c!#@6$g043@SAkQ1GQAXO2QASO5Q!'zx&8QAjO3dQ4QQ4NQ1@Q22Q1cO1SAlO2!/#u$f1f0OL!+?%,Tg05D5SAm!$4Z%R!$4Z8!5QG&Q!#A?-!s;$!#A?,!s6,!#A?$!s6,!#A?$!$9+,[!sF1!#A?$!$8d,U!s61!#A?$!s6-L!sV2S!t-2W!tN2P!sF2!#A?&U!$4ZY!#D7%!$4Z%Ang05E@QAgO1SAof0!'oM%9Q18O1SAp!#w`&5FJSAqf0g05GWg05HeQ<kg05J3O2QAoO2O2Q;{O3SA!9N=$@Q1yf2!#`l$s!'zf%Tf1!/\V+pB!65i%g05K<SAt!#H3%QQAnQAgO4!+OB4!5^l%6Q!+R200!'qC%!uB$LF!uB&uO2O1g05MNSAvQAn!s_$g05N[!sG&wO!-\f$!&E?&i3[1!$WU$[O!+^s-TQ!yy+S!yy9W!yy7W!yy2W!yy2W!yy2T!yy2W!yy2T!yy2T!yy2T!yy2T!yy2T!yy2W!yy2T!yy5V!yyZ!tn$V!yy+xQ!yo,ApQ!y7+!y-+U!y-8Q!y%+RQAx!y%/!/D6,!xj+xQ!x`%QAvQA!yD&!xQ4!xL%!+KMA!/C&,!/Bn&!+Me,Q!+M`$YQ!+M[&XQ;8Q!+MQ$WQ!+ML'WO1Q!+MG'WO!'nq%Ay!|6%!+MB,WO1Q!s=$!uy$!+aiJ!zU1U!zU9Y!zU7Y!zU2Y!zU2Y!zU2V!zU2Y!zU2V!zU2V!zU2V!zU2V!zU2V!zU2Y!zU2V!zU5X!zUZ!t-$X!zU+z!zUCW!zUBTQAz!#4X9!-2t%6T!#4X9z!zl/z!ss&!zl3!xR0V!xR9Z!xR7Z!xR2Z!xR2Z!xR2W!xR2Z!xR2W!xR2W!xR2W!xR2W!xR2W!xR2Z!xR2W!xR5Y!xRZX!sc%!xR'{QAof1!xR51yf3!#::$|!x[&X!x[BUQA{!#42/!+nm+1!xD'{!xD/{!s\&!xD1!#4&B!/I>+!/I&&!#4&4]!#4&'\!#4&+[!#4&+[!#4&-[!#4&'}!#4&3[O1Q!s=$!#4&N!zP+X!zP9\!zP7\!zP2\!zP2\!zP2Y!zP2\!zP2Y!zP2Y!zP2Y!zP2Y!zP2Y!zP2\!zP2Y!zP5[!zPZZ!sc%!$S|%Aof3!zM86!zM%~!zM&[!zMBX!wK&Y!wK9]!wK7]!wK2]!wK2]!wK2Z!wK2]!wK2Z!wK2Z!wK2Z!wK2Z!wK2Z!wK2]!wK2!sF,=u!w<S!yL&!~f&B0!#7N9!-:]%6X!#7N04!~0&B0!~0-B0!sP%!~04!x:47!x:$B1!x:&\!x:BY!x:&Z!x:9^!x:7^!x:2^!x:2^!x:2[!x:2^!x:2[!x:2[!x:2[!x:2[!x:2[!x:2^!x:2!sF-!|_']!|_Z!vR$]!xI+2!#7</]!x2+5!x2'2!x2/2p!w7$!x20!+heHi!+he-bQ!+tS&!#7E4a!#7E'`!#7E+_!#7E+_!#7E-_!#7E&B3!#7E3_O1Q!s=$!#7EO!zI19f1O2!zF&^!zFB\!zF&]!zF9a!zF7a!zF2a!zF2a!zF2^!zF2a!zF2^!zF2^!zF2^!zF2^!zF2^!zF2a!zF2^!zF5`!zFZ_!sc%!zF'4!zF/!+ym,8!zF'4!zF/4p!w7$!zF2!wS-]!wS&^!wS9b!wS7b!wS2b!wS2b!wS2_!wS2b!wS2_!wS2_!wS2_!wS2_!wS2_!wS2b!wS2!sF,A!$xsS`p!xL$!wD'5!~d0!,#_+9!wD'5!wD/5p!w$$!wD-!~bH!#9/,!1}a%6!1}a$SB6!~|/!1}d%6ep!,/@'O3!sT%!#354e!#35'd!#35+c!#35+c!#35-c!#35'7!#353cO1Q!s=$!#35O!z-'_!z-&`!z-9d!z-7d!z-2d!z-2d!z-2a!z-2d!z-2a!z-2a!z-2a!z-2a!z-2a!z-2d!z-2!sF-!~['c!~[Zb!sc%!#C\&!~X-s!z:+!+W'0a!vw9e!vw7e!vw2e!vw2e!vw2b!vw2e!vw2b!vw2b!vw2b!vw2b!vw2b!vw2e!vw2b!vw5d!vwZc!sc%!~6'8!}m/8p!z_$!}m0!w;$B6!w;+=Q22QAYO1SB9g03nWSB:p!wE$!+^:%!w#$f!$>p&1g03o_Q3>QA\O2SB;!t%+SB<!$@`+!t48!xI+b!xI9f!xI7f!xI2f!xI2f!xI2c!xI2f!xI2c!xI2c!xI2c!xI2c!xI2c!xI2f!xI2!sF,>!x:Tdp!yB$!x:'=QAZ!x:+=p!w[$Ab!x:3!#6c,!$'+&b!#Hl0>QB9Q!xD%b!xD0g!xD+Q!x7-!#@~$ef0O1QB<g05OdSB>Q1!8Um%9f1O!+O-$FQ19f2O!,^n$!'-q&61f3f2O2!s/%1O2O3SB?!$<|%!sI+!+4h$!s/$!+n&+9f3O!sA%!tR&SB@QB!&UV$9f4O!t$%!sB&g05PB!,K;&f0!8Rc/!s-%0i3\2b!#cJ$\i3]2b!'9i$]!s+$XSBAQ!uM4B@pB113\!s+$]!s+$XSBBf0Q1?Q1zQ1?QAY!7yl$BCQB9!$Ie&YO!'0i&!6{#$BC!uU$!s1$9O2O3d!$Sj%9SBD!#ED&!su,Q2;!s2%O2dO3QB9O3SBEQ47Q1@QB9!sT$!x[3!-K[%6d!x[1@f0!xZ&d!xZ0i!xZ8i3^1b!v-$^f1QBCf0O6!#>S&l!sz+?QBC!s{&c!s{0h!s{8!#=,+f!#=,+f!#=,-f!#=,'F!#=,3fO1Q!s=$1O2Q12!tF&e!tF0j!tF3DQ!#?a%GQ!%_Z2>!&5V/2zO2SBG!4?c@Q!4?=E!$gxG7D!%J]$!$C3,!%K\]!'WT%D!srKm!$CrCmQAM!'Dm&!%L1L!w2,!$s3%>!,<R$f1O3Q7M!$Gn$f2O2SBHQ!4;R$2=f3f4O!$Hl1!$Bp4!s+$Bf0!#7C%i!%mb'lO!/aN,p+02Gp+02Kp+02O!->m&Q!$pP'!sP%!8s>+!s5'!ss&!-M<%g07_!&@#&iO1O!0T\&!ze+i!ze&Q2K!s8-!z7$3Q?y!s:&!zK%Q!%INe4rO!%G6B!$Lc$S!%G6+SBIO3!up,!tx+!|1'SBJ!$MC$BJ!$UJ%g07`J!sL&k!u2%!&RB-L!w5'2b!&C='l!w:%:!$G?&QBIO!+Ll$K!so0!sW+!$Na$!9%7%j!s{-!vz+l!~a+KO2SBL!ye,!~k/m!sY/m!sY&O!,G_$!,^I$3g07`jQBL!t<'K!u9/SO2!t#$!v=+!t#-f0O2SBM!v<&M!$R6'0123Q=\!sm3!$U5-!8i=$!$YO-!s>%nO!$YO8!$XN,!#4S7>`!#4S&b!#4HA!$PaE!~lE!#4&[!z_+SBN!su+7G!#3E$!t+^7B!&>y0!srC!#4};:eO7SBO!%'of@Q!#7j%BO3SBPO!$StFBPQ70Q!%T:'!#6YN!y/'8Q=^Q7M!yV02=!#Ag%1TQBHQ:i!$~0+MQ2j!#6Y$SBQ!{1&Q!$ZA5!#6i4f0!zv+70!}t070O1f3f4p+02>O!tz%7i3_!-N-$!$R+$_i3`7!+Jw$!$QR$`i3a!s7&!$R~$aQBKf2O6O2!~S1A^O2SBRg07bD!s=-!#413m!#410!/}r$2;!#41&O2O6!#37+BLO1QBRO3Q:I!u8$p!/p|0!s0$f6p+!/xs%c!-F5&H!t&&O!-G{'S!s84U!s80!-ME&6n!s8/J!s801!-ME%!s81Q!s84R!s84S!s84V!s84W!s833h!sJ4X!s84Y!s8+!-ME&!/tE1f6!#Yk$kO3g040\p+071p!vP&!vp&f7!#Y|$70Q;7O2SB!t~$lQ2SQB;f0!#;KCBN!%]6<^!#:q&!slCg042<SBT!~9U!#Bw%r!$w;$BU!%\{+2w!%\{,!%wY[6FO2!#5~/!#35A!tO$>R!#35+!99d=E!$Zx%2S!$^5$BV!u'$!~g&6F!#>+%WQ2=QBVQ2!~a$!#>f+!sg0<3QAkQ1CQB;O2O1SB!sw$Y!sw+!sl&Y!sl+ef5g05P!/wM$!#HS$71O!1i2+!s3%!yI%O1O2!y9%2q!sA';7p+06!$m+1!$g[%73O!$g[47!3zi$!$g[375!sS&SB!,Tn1!'QW5!sW,!%%T'!#38$BZ!'YG&!sJ+p+06S!$a//!,PK/!u00!$jr-!u<+5!u<75!u<:7!u<+[!#7N1!%$%~!%$%&S!%#s[!%#p2AP!%#h?!%>N'B[!&Nx$!%#p,7!3rg%!s2'p+06U!%#p/!,Tl5!s+$W!{/'!zE'g046!$q`&eO9Q1!0Li$FQ:JQ30Q;6f!#4]&\O1Q30!0ZW$f!%uVH1GQ:J!0x4'!s@28kQ8k!s[<!s%%!sS,!7aM%!#9&&0g05TnfU!/i/$fQ!/n6$!;`r$!/v,$!/|9$!;gT$!;k8$!03L$!;mI$!;ra$f5!$H~,VSB]O1O2i3b:is_req!-1u&3bi3c!s:&wrap!s:$ci3d;is_self_blk!s;$di3e6is_wa!s_%ei3f7is_bac!sG%fi3g7is_sane!s7$gi3h8is_code!sZ%hi3i7is_wor!sZ%ii3j7is_len!sH%ji3k7is_next!s7$ki3l7is_hav!s|%li3m8is_ndi!,eU$3mi3n!sZ$le!$|c$ni3o!sI$cod!s[%oi3p;is_dist!uq+pi3q:!tK%!s:+qi3r!sO'!sd+ri3s!sO&!s:+si3t8is_extra!s8$ti3u9is_offs!--Y$3ui3v9!s_%gth!s9$vi3w!vU$!t@'wi3x!uW$!-6^%3xi3y=is_window!wF+yi3z9!s=+!s9$zi3{8is_w!vL+{i3|!s8$!vM+|i3}!s8$siz!s8%}i3~!s8$!tQ+~i40!tQ$ea!tQ$40i418is_total!s8$1i42!x:$he!x]%42i437is_dmax!s7$3i448is_flag!s~$44i45;!x&&dic!tq$45i46!xr$!z+&46i47!xr$!,jm%47i487is_m!w2&48!{sq!-,M%001V114814714614514414314214114013~13}13|13{13z13y13x13w13v13u13t13s13r13q13p13o13n13m13l13k13j13i13h13g13f13e13d13c13bi491X!uM$9p!#H2%!#4G/:Q!#4=$:!#4=~!#4=M:Q!#3B$!y@$!#aK$c!s+$!zl%!yj%f!s+$g!s+$!{N%i!s+$j!s+$!{#%!y_$3!%/H$!}^%o!s+$!#3z$q!s+$r!s+$!zT%!|Q&!s+$v!s+$!{\%!$u=$!%1o$z!s+${!s+$|!s+$}!s+$~p!{,$!s+$1!s+$!u6$43!s+$4!s+$5!s+$6!s+$7p!y~~!y~~!y~>p!yy=A!yy&A!yy~!yyOA!yy~!yy~!yy~!yy~!yy~!yy-C!yy&C!yy~!yyOC!yy~!yy~!yy~!yy~!yy{OB!#WH%1Q1LQ!#Vc$of7O3f6O3g05VT!#u]&72!#W7%1!#IX%^!si$f8fIf7p+06lf0!#vF%!$='$n!3<K$1!2AQ$@!$Uy$!$#i&73O!$#i$O!%80$13^p!;EA$yfI!s_$fAQ4sQ4NQ4OQAq!s2$^QAp!3ES%8!9Gp%B_!s=&5K!s/'HQ4:QApO1SB`!#~8$SBaO2O2SBbO2O6!ts3w!ts5!#Rv'!tk+f}!th&w!th%w!th-wQ!t-'c!t-%!#n^B!#XD[8QO2SBd!#YC+!$+I$e!#XRHeQ!%j5'Bd!,6U+67O1SBfO2O3!#Xm'!#Xk<TQ2=Q8Q!tH$Q2=QA\Q2>Q8QQ!sh$!#XU/!sQ$3_!yE$Q2=Q;7Q2>Q3_!sQ$SBgO2O2e!sM,1HQB^O1SB!;kl%BhQ!sJ&O<!$i'/!#}7/fJ!1=:&5WiO2SBif8!#}>00!sG+Y=SBjQ1H!{/&2!th$!xT$2!s[&O!,]a,1yf0!8zn&~!3LY+1~!3M?$BkO!<0g$Q!$ma&QAqf0!zd5!s^&8\!$#Y$!sF/1_Q2OO1SBl!sN,Bl!sN/BkQ!{+'O!$nE$!tl&AsQ1yfL!$Fw-i4:2rgpB114:O2O2i4;2R!#55$;!$J&/!va3KQBi!-h=%!vT3Q!vO/3!vO/9!vO921!v5&SBm!v88!}h+!uy%!uq$!ue+21!ue3SBn!uh0M!$Ia2!ub%!u\%!$@zQ73!-YF%!-y{$!-YF-!/47%!0Mx%p!0Lw$!sQ%!$@w376!#5h%o!sS$f=O!$idP!wS1MQBif;!wSE5!wS/;!wS-!w>%!vU2O!vU9!tM5NQBif<!tM11!tM0B!2vc$2!sL&!xp21!xp,!tU1|Q1yfP!tU7!w|S7!w|&6!w|4;!w|&!0M7$p+078!w|%6!w|6:!$Eu&79fA!wyM!vL0PQBif!/$e13!ws68!ws/>!vV74!vV;~Q1yfS!vV9!sf-5!sf:B1Q1yf!$z>34:!w<S;!w<&!-uq$SBp!w?/!/1s%!0L2%p+07<O3SBq!sW%!wB5>!|@&r!sV$fEO3SBsO3SBt!wKI!$\~'!ul:1yf:!$Uv%fW!ur6!-|YP7!/1@%7!/1@37!/1@%7Ap+07@!v%$!z0%=!ul6A!z0+@fH!z0G!-za%!toE!4Le%7!}o2;!-R247!4Lv%!t{&!uT$!u$%<!u$6@!wn&u!sS$fGO3SBvO3f;!u-9fD!-RK5:1!t^+:Q1f!<Jn%!t^+@Q!0RN&!tM5?!vO+>fF!vO$:fE!-RJ/!#4A%rO1SBwO1SBxQ!-RZ'Bp!tG+!/-=%QBxO2f!48p$SBy!z}-!zi'Btf9fDQBxO7SBzQ!-|F$!so-VQBi!sg&QByQBAQ!$?Z01c!#En%{QAl!#x_%1c!$?Z2{!$?Z'Al!$?Z1|!{$'!su,!$?Z%1c!#>W$AlO3SB}Q8R!~>${Q!$?Z57=f0!x~6X!$E6'7<!$==-7AO!$E68013^QBDQBE!t='C!t=8>QB{p!|/+SB~!tA+Y!$@t&7=!t@0B!t@1SC0!tC2|QB}!#Hy%Al!tC8?!uZ%!#6}1Z!$A9'7>!t@0C!uZ>fIQB{!$B1,!u7/QBCQ!tl+f0i4<3HmspB214<!w|%QB9!2bL$!s3$Al!s3,f5O!-Xx,Bx!zn&1wQBsO1SC!%K#$C!0i6&K!zK&sf9fDO4SC!s=$!-Wf$BqO1SC4QC1O2SC5Q:|!sS%!-Y<$!sD%!3-S$!s6$sO!1D/$7:fDO5SC7O2SC8!$$3'C2!,kr$C3QC8Q!-YH&!tJ%!3W]&W!s8/SC9!s;$X!s;'O2SC:Q1Y!u%,O3SC;O2SC<O2f=!t+$9QC<g05aEp!#3s&9QBs!te$!w_,?!w_&SC=QB;Q:!u|'q!sQ'!#Ng%!$&`$gQC!3'6$6!$8I'7<!sh+>Q!$8L,7!6[C$!$8L37>!sV+?O!#xc/SC@!%kp'7@!sL+A!sg'!s>'!%ks6!{9,!sy2B!%kv'!|v%LO2SCC!sd'!s>'!%ky6!zr%!&CC4CD!%k|O7H!tE+E!t0'!s>'!%l#67J!tE:F!%l&47!2X5+SCG!&D|$CH!sw&CG!%l,?!t6$5!&D|;CI!%l,-7GO!{`$J!%l017!/\$'2!%k6/7!2WJ/!sy'K!%l347J!&@v5CL!%l6:7J!s~2!sU$M!%l9O7!,w9'CN!t0&!s>+!%l<67S!%l<7SCO!$%L+!,ui'CP!sd'!s>'!$%O7!,u^9CQ!%lE-!sd%SCR!%lH17T!w;4!s>%U!w;7S!%lK47V!w;7T!%lN:7V!w;7UQA6Q!&0657WO!,R@<!sC%!&@w'CV!$%Q'W!#6/$5O!%g{~!%g{R4!,bl,!s|$4=!|k'=O2eQC>QC@QCAQCBQCCQ!~xJCEQCFQCHQCIQCJQCKQCLQ!{'JCNQCOQCPQCQQCRQCSQCTQCUQA9QA:f0QCV!$,S/!41D%!w$1!&-E~!&-EQp!vr,>QC=QBXO2SCW!#4x%Xe!$5`8!#7o+Y!||0A!||:!#7o&SC!-cS2C[!#GW%!#am2!$J_D!$<G\!$GZ$>AQ>>O3SC\!s='<!s7$!&AH%!%tfH!s`%7BQ>R!s^%C!,>H5!tx^A!$=H&DO!&M_%!t@+4rO3SC]!tuNC]Q?v!sl/>AQ7!#d#-!%uMP!$=?'jQ2jf!4Y=$!,rT$C^Q2>Q4v!s4$!,r]+APQC!2g%%!sb'>C!7QE$2>f!6yO$SC_O!&Iz&C_!&8K%!sN$!&n'$O!$7k4Af0!y~/A!s0&!$;pB!u60!s[$?O!#k\$SC!7YP%C=!tZ%CW!t]$`!tR+eO:Q:`QC:QC;Q:Np+!0zd/p+07<Q!#U5'p+06jfhfg!#CK&W!sQ$!|:$!s8&Z!s84b!s8-!#jpA!,4EVBeQ4k!,yS,4Q14Q!:71'Ca!+#b+6!#j+<!#kK%QCa!'cs,!#ix'!-XN';7Q8^!-X9$3aQ;7!s/&BwO1e!ue&:OQBwQBw!y3$!ux&!0|P'2p+05Vp+05R!sB'i!v<,!#8Q~!#8QO!$?Z%!#ofZh!x3h5Q15QA[O1SC!2/d%SCc!$JQ,!#4@%!+dg92O6O8!tYh5Q14Q!tQ,d!tQ6dO8!#py<pB!$CS4T!z0-cO3f!=5=%!s<-dO3f!~~&O2!$Cg2!$eK'kp!#B1&SCeQ2=!s8,Q6!2=g'!s@3!#4++!#=Q~!#=QU!v5+;7g05h!4C\%!ua/!,@w$Cf!uG,!6~$+!va0!sh$i!1pY%!sV3!v9%!v{'eQ3jQ;7!sF&!}@$!s9$BwQ3kQBr!s7$ODg05k4SCg!#bt%VQ8=QApeSChO2SCi!$|\-7;!$|\/C`Q!$|M,!#7A$!$|M+!s6-1l!s615D!#3>%Q!$|M,!sF-3H!sF13U!s615I!s62L!sV2S!t-2W!tN2P!sF2!#L4&>!%%pX!#9E$>!$|\%g05kRSCjQA`QCh!zQ$1Q22g07cZSCkQA_!u7-!#UH'!71n+3\O2SClO2O3O1SCmfRQChO!&JS$@QCm!$]E'@QCiQCmO3Q!x++WQ8>!x+%nO2SCo!x+0<!%%b77@O!%%b4!s;%!x;-@!x;2@!x;2=!x;2@!x;2=!x;2=!x;2=!x;2=!x;2=!x;2@!x;2=!x;5?!x;Z>!sc%!%2~%!x6&n!x6+!$ba'!tB$A!-^i$CpfSQCn!wl,p!wl/oQCpO3Q:`!:RK$7Af;O2SCq!~w$!#p1,;!-h~$CrQ!-h~&7!3V/%SCs!sP3FO2SCtQ!-h{,7A!$u0&7!3V5'SCu!s_3HO2SCv!u@$!$|@%!{^$!uM+>!$p]&CwO2SCx!sm%y!sm3KO2SCz!sm$!$pt+!sc$Cw!v2%{!s`%|!s]0OO2SC}Q!-iD,7!3X<'!u,/~O2SD0O2SD1O2SD2O2SD!%+G&!=2y&Q!#le%!$~d'7>QCxO2QC{O2SD4!15V%1xO3SD5!tU,<!#~C,D6!#LU%D7!#bO$!t{-4sO2SD8!$25/AO!$25+!v124wO2SD9!$0o+!3WA%SD:!sP3yO2SD;!sP$N!sP+SD<O3SD=!sS3|O2SD>Q!sD%?!sD3!vG$!%vt$l!tC0A!wx3!vl$B!-p;$DC!sD36O2SDD!9%F'7!:0^+SDE!sP07O2SDF!sP27!sP%GO2SDHO2SDIO2SDJO2SDKO2SDLO2!$4F'fX!vy&M!s6$F!$6;4BO!$6;2SDN!$5--7=!$6{$DNp+01QQDMfPQ4sQ!$5X%D8f2!$6\+;!x}$O!s@$:`QD:QDL!t[0!x#$P!t[3T!tX&!tS/Q!tS3wO2QDQp+01MQDPfPQ4wQ!$5}%D9f2Q4wQ!tH-=QDK!tH0!xw$R!tH3N!tH6S!tH3yO2QDSp+01IQDRfPQ4y!$7Z,y!$7Z%!tX%;f2Q4y!tX/?QDJ!tX0!y|$TQ!t65|!t6+EQDTfPQ4|!t6-|!t60>f2Q4|!t6/AQDI!t60!zn$U!uh2!zy%!uh2V!tX3~O2QDVp+01AQDUfPQ4~!tX-~!tX0@f2Q4~!tX/CQDH!tX/!{v%W!tX/5!#p~'SDX!tL250O2QDXf|QDWfPQ50!tI,50!tI0Bf2Q50!tI/EQDG!tI0!|{$Y!tI/!|\+B!}-+!tX'Z!tX36O2QDZp+04mQDYfPQ56!t[-6!t[0Df2Q56!t['!tR/!}}$[!tR=7!tR/\!tR37O2QD\p+04lQD[fPQ57!tR-7!tR0Ff2Q57!tR&!'M'1Cqe!vA$3QD7Q:`QCsQD!#30/5CO2SD]!yG2!#;d$?!yG1^!ts3CO2QD^fxQD]fPQ5C!tp-C!tp/Crf2Q5C!wy-CuQD1!tU0FO2SD_!tU2!#<i'B!#<i'!3jt'!td'`!td3FO2QD`ftQD_fPQ5F!td-F!td0tf2Q5F!td/yQD0!td0HO2SDa!td2!#=n'?!#=n-?!#=n&DbO2O1SDc!tr,d!s{&22Q!#Ex->!#Ex->O1Q!#Em&Q!sX&Gg03[mSDe!sW/CQ2DQC?O2O2SDfQ1!%0\$@Q22f0O1Q!tF'2!/H9&!sd7!#Ve$!sa-!sL,?!sL+!ti+!#wG&!s$$1SDg!t:&!t72C?!sx,!sJ$!s{6f!2d4$!sa-!&4C&D!+#h$CwfDO6QCxg07df!u0-Cw!#x>+!#wf'D!'6K&!s>+!#x>7!#wp'D!/w:1SDj!'dL+!%1a1BGQ4d!%1V_!#X687GQ>G!%>_bj!%?S9m!%=wO^!'gA,TQ4pf2!#p=&f1f2O3QBH!vL/p!%=V2!%+5%D!7sV%Di!{u,@!{u&fEfF!%,p&pB213_O3O6!{m4C?O3g07f?!s:0QDhQDj!#\u/!$vnW7I!%4r+I!v>C!v+'8Q?!:v0%4pQ!/KQ5!tw%B!%-l$N!#Xf&i4>!%0'$6!s{$4>i4?!s7&6!s7$?i4@!s7&!#r-$@!u\k!%6'<!ybC!%?x-!#k|-O!vJM!+d^$S!#3^$!vQ$7K!vQ4!}G+!$%a&fG!#\>-4>!v@%!v5%O4O6QDaf1O6QCvf2Q5H!#7R-|QC~!#7R/KO2SDk!#7R2!#MS,?O1Q!#7C$!#96-l!#7B+!#Nb/A^O2SDmO1SDnQ!sL&GQDm!#64/!#8L/!#Qc$!#5r3NQ1@QDnO2QC{fAO6QDkf0O6QCzf2Q5K!#>z6OO2SDo!#;S5W!v['!#O7$!#;S3p!#;S2OO2QDpfkQDofPQ5O!#;S,O!#;S/}f2Q5O!#?'1QD5f4!u>$:!&bY&!#S]1!#SS&QD!&Z]$!#Ns,!#SD7!sN%!#OE1!#S5$5I!sk7z!sA$L!sA-!s>%!#RB6!t'-!uO&2QD7O!$U}&!u1;3IQBvO1SDq!u9Jq!u9?q!u9=q!u9Gq!u941!#TD,Bv!#Sz'Q!#Sb&!uW&Y!sl$QBvf;O3ei4A4G18'!|Z$Ai4B4G22!s4%B!xK&:`QC5QC7!#TE%8}g05o<SDrQC1O1QDrQC4O1SDs!uD,!2{H'!sI%8~!sI&tO3SDu!tx&<2Q3Z!s?&v!s1$1O1O2Q<2QDvQDvO2SDwO3SDx!#oQ$8}QDs!#Ut$DuQDx!|A$!t8&Dt!#ou'DwO2!&g^$62_!{d$!#cP,!s06p!$O/&:Q!$8g$;5!s\2!sC$O3!$%z~!$%zQ!#8FA!#>QB!%H$/!#7^B2=f0f!#m<&;f0!v6&TO1O1!#7:+!#lR~!#lRM!wW/CYQC[!$1q:CO!$1q4C!%8S1!#{a%aO!%8S]!$'W&!$++/!0v|$!$++4E!sS&SDy!#EV0!$/['!tw%Dy!%6;4!<tp%!s2'p+06c!%6;ICXeg065!'lO'j!#~#0!=A4+!#}|-!sE'!#4%$!'3,'!#nB'!#~P0!s>,!%?#&SDz!s]-N!s]:!s>+2R!#5<&!'4='!#nm'!}_+O2SD{!si/D{!t;'|O2g065nQDzQD|!|OC!&{P[!'Tn'!sSA!'=T$!&{M,!#AuG2=f0QAN!$+Q%OQ>WO2!}N-!#mI'!}N'QDzeO3O3!0L`&QB!/y/+i4C4Hfr!$cW$Ci4D4G26'!s4$Df1f!08ZDZ!sLG4;!sL7!/vM-!s+$]i4E3HM!s9$4Ei4F5E!%4P$214Fi4G3Hml!s3$Gi4H3Hm8!s3$Hi4I2E!#D@$Ii4J4Hput!s4$Ji4K2!0L}$4Ki4L2r!#:p$L!s+$!$Md%i4M4__rc!s:$M!t|$<i4N4Hinv!s4$N!u2'!0:^99i4O3Hfr!sS$O!sSEP3H!>'t$4P!sSC!s+$2!vZCi4Q4Hsok!u8$Qi4R3Hfb!s3$Ri4S3Hv!s3%Si4T5Hpin!vo%Ti4U4Hsc!w4%Ui4V3Hs!u|%Vi4W3Hnz!s3$Wi4X3Es!s3%!1P>/6!0Z3'!34Z-O!0Pc$gS!sK,!sH2f0O5!45C%{f0O1i4Y1sn200114Y01021112I1113Xi4Z2s!tp%Zi4[3Hlr!s3$[i4\3C12!s3$\i4]2NB!s2$]i4^2NH!s2$^!$bRQ6!5lB%6!5lB36!0^g%!36~,FO3SD}!sT&!v2-IO1QD!24~Gei4_3P2!$~=$_i4`3P18!s3$`!x`+!0E<:4a3P2!}k%a!}7Ci4b2P!}=%b!sREc3P2!%#~$!0N8D4d2P!%$d$d!{]Ee3P!-1Q$4!0N7D4f2P!v%%!0N5D4g3P13!sS$!0N4D4h3P2!%&C$!0N4D4i2P!w&%!0N2?!#3K$j3Cd!%@K$ji4k3C!%A~%k!x9El3Cto!sS$l!taEm3Cti!sS$m!sSEn5Cout!%&`$n!sUEo4Cin!sT%!0L$D4p4Cna!u-%!0L&D4q4Cao!s4$4!0L+D4r4Cn!sT&!0L,D4s4Cna!v3%!0L-Ci4t4Cai!t&%t!sTEu4Cn!sT&u!sTEv3Co!%GT$v!sSEw3Ci!sS%w!yuC!s+$_!s_$`!s+$!0YiC!s+$b!sLH!~FD!s+$d!sLHe!sLHf!sLHg!sLHh!sLHi!sLH!0X{Ci4x6Fdis!|b&xi4y5Fle!|C&y!se'!#5[<z6F!%Rj'4z!sVE{5F!%S0&4{!sUE|5F!%Oo&4|!sUE}4Ffl!#9v$}!sTE~5F!%U/&4~!sUD503F!0Z0$50!sSE14Fb!#60$51!sTE25Fjta!w;$52!sUE37Fm162!#:u$53!sWE46Fn!%W6&54!sVE5!xs$!sU%5!sUE66Fflush!sV$6!sVE73Fsv!sS$7!sS?!z_$582CR!sR$8i592WI!s2$!0B_Ci5:2R!sR%:!sRE;2C!sR%;!sRE<2S!t^%<!sR?!4S+':i5=2PC!sX$=!t+E>2PB!sR$>!sRE?2PX!sR$?!sRE@2PS!sR$@!sREA2PL!sR$A!sREB3PNO!sS$Bi5C3PN!vf%C!s`C!xfED3G!#Dy$5Di5E3G!#Dy$5E!tbEF3G!#Dy$5F!sS+!zJ<G2G9!sR$G!sREH3G!}&&H!sS?!u6%I2G!sR%Ii5J2G3!s2$J!u4EK2G1!sR$K!vB?!sR%L3G!#EY$5L!u4EM2G!va%M!sREN3G!#EY$5N!sSEO3G!#EY$5O!sSEP2G!wb%P!vaEQ:Xwbits_rngpB215Qi5R9Xwrap!s9+Ri5S3Xfg!sz$Si5T3Xbk!s3$T!w2EU3Xh!#7K$U!u0EV4Xms!t6%V!sTEW4X!0l<%5W!sTEX3X!#9R%X!sSEY6X!%bo'5Y!y<EZ5Xli!%dj$5!#X+Ci5[6X!%dv'5[!t,E\5X!%d#&5\!sU?!xC%]4M!v7$215]i5^6Mmap_W!s6$^i5_!s6%P!s6$_i5`!s6%S!s6$`i5a!s6%Z!s6$ai5b!s6%f!s6$bi5c6Mleftc!s6$ci5d5Mou!s5&di5e3Mfr!s3$ei5f3Mzs!s3$fi5g4Mo!#Y\$5gi5h4Minp!s4$hi5i4Mwin!s4$ii5j6M!#A%%215ji5k5M!#@a$215ki5l5M!#<&$215li5m3M!#W'$5mi5n4Mrod!s4$ni5o3CSb!s3$oi5p5Csp!$n`$5pi5q3CP!v3%qi5r3CI!s3%ri5s3CI!v=%si5t3CS!s@%ti5u3CS!s@%ui5v3CSI!s3$vi5w3CZ!sM%wi5x3CZO!s3$xi5y3CZ!sM%yi5z3CZ!w0%zi5{3Cf!sZ%{i5|3Cf!t%%|i5}3Cf!sZ%}i5~3Cf!sZ%~i603Cf!wa$60i613Co!sg$61i623Co!sg$62i633Co!sg$63i643Co!sg$64i653Co!sg%5i667Cnofas!w\$66i676Chook!vz$67i685CTOT!yp$68i696C!#?m%2169i6:3CWB!s3$:i6;3CP!sP%;i6<3CI!s3%<i6=2C!tN%=i6>3CZ!tu%>i6?3Cs!xr$6?i6@4C!zu&6@i6A3G!#cJ$6Ai6B2HV!s2$B!|kD6C2HF!sR$C!sRED2HX!sR$D!#4xC6E3HRC!sS$!#;gD6F2HM!sR$F!sR=i6G3HE!vC%Gi6H2HP!sY$Hi6I2HE!s2$Ii6J5H!%o:&6Ji6K1!tS%Ki6L1!t2%!+k^$[!tJ$?i6M1c!s=$!#bw$Yi6N1v!s7$No").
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
