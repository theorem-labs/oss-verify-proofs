(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.IK Require IConj.
From Stdlib Require ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S Require SBase S_Entry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S_ZA () := KReplay.lz_vm "#,U4I4ELinuxProcessSemantics5Riscv7Prelude4tree00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list!sF?prod!t+?8positive00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only2IK4ZMem3memI!t'v5IDefs3!ux$C!t-|4sinv!w#25Logic2eq!tGzZStep6zget_l!uP}3kSPC56Stdlib6ZArith6BinInt1Z3add!tI~c_uK!{Y?3K!zqF2!sKG1!sKG3!w+~kGP!vg~c_K!u2~kT!u2~3kA0!|g9or00!y5@1!sD@2!|B~kS!t+~3kS0!yB~c_p!u2~kS6!t+~kS7!t+}5t_outC:!t-r4UnpW3I9S5SBase5s_st!#6Sw4IMem5st_a!u;~:i9s_code_06R_segs!uA|7strm_at!t/xZArr7mem_arr!yi}6N_LENS!t/}7N_CODE!t0x6ZCallL6mpostLC;!yi{4S_ZA8S_LeaveA7fp_cal!#A$yConj9elim_treeK!t2|5ctree02!t0~!t0%1!~I}4Base6rom_ok!}:yMem6mem_w!}9~:STATE_SIZE!t3}4c_ob!#:8}c_osz!#>R~_w!t+~wsz!#<D~Base7i_frame!#<F|i_cst!u=~!u='hooks!xY~c_q!t+~c_n!wIxTSet8realize!v<yZStep4zcfg!xS~!xS$8L_UW_RET!u>~zup!#Tg~RNG!t+~WIN!#7Q}PRO!u3~4MODE!#Ab|7S_Entry6S_Loop<reach_bound!#3;}6t_modeC!#TU65proj1!#;B}!uY$!#Ux73and!#a'~7t_flags!~ot5zspec6zmodel<InflateState4HEAD!t>~!t>33BAD!yN~t_c!#SYv!uF=7LENLENS!#cX;2le!yG~t_ncod!t0~7t_shave!wz~t_nlen!vC~t_ndist!wi>!yH~odel6ZIface7arr_ge!z]~!z]5order_a!tA~!tA38CODE!#W'~fs;ctable_li!zW~s;codes!t3$!#h]};!uA$!t5%!wl~!wl36LENEXT!}+~t_extra!t0}8t_length!#;u~!#;u2DIST!}v~!}v4DIST!wn~!vd$offs!#4D~!#4D35MATCH!t?~!t?4COPY_!y>~!y>4COPY!#;z}ctx_ok!#Ut~Base7ROMHI_!#gu~ctx_lin!vI~ctx_al!u9~ctx_se!#u:}4c_zc!v@~c_cin!#LE~c_cout0!#B_;4lan!#V<~kRA!t+~kS1!t+~kS!$+T~kS4!t+~kS5!t+~kS8!t+~kS9!~0~kS10!t,~kS1!$-&,!#Wh,4True01I!sB=0I!#@l~!#@l1codeptr00K!x7}ist01!$9#<pow!sC=mul!sC=sub!#8B~_W0!#AX~!#AX3HEC!$7:xZStep8two64_e!#lz}8WIN!#vu$!#`J7not!$#9~!$#9-9wsz_fact!#dQw!$%]%=!$%]$_stableK!$H:@2K!$H:@1!sfB1I4!{m&9micromega:ZM!s1';!|&%!uW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!u`=3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!$Nd<uni!t\?4kind!vD8!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!zZF3Op2!tg8!sp2!|l>!vb$!sF=6option!tZ8!t323!t}I5!spE4!w1F1!yL<8B!sJ&!sH6!|Y-CZ!sT$Checker_sound!#@A72eq!#@?3!v_-bool!$HE-!sF81!tZA=!tZ0!sR6!}3&4fi!#Knx!#7y%:wb!#7u%L!t4w4ZMem7mem_u6!#Im}9JTAB_ADDR!u;~em_u32!#>$76eq_!wnz4ZTac;zu_branch_bK45stdpp9bitvector;definitions2bv!$OZ?N02C!sg@4BvWfK!$_x?5Instr;!t_&cond!$<Q~!$Gt+28RF_93708!t<~!t</E!t<~!t<5D!t<&!yw78!yw%_r!#J:<eqb!sC<6modulo!|'|9zu_ld!~B$!xv~!xv372!xv~!xv4!t<~!t<1D!t<&!#3Sz?zadd_ass!sE$ld!y+~u_lw_u32!y+~!y+56!y+~!y+56!y+~!y+5!$\#w4ITac=zsetreg_lemma!#8r@8bv_swrap!#;S;sym!#U/xCall=!tJ$32_small!#EZC!#Nd%5!sOK7!#F,D5!{7~!{7480!{7~!{74!t<~!t<1D!t<~!t<5!vh%4!vh~!vh54!vh~!vh54C=!t<{!#\Y03FXG5!s1$:leave_rc_!$K6~zget!t,}9zget_!$J&~fs5t_cin!#P?A2!#d8}zu_opimm!#INF5aluop!#IH~!#IH41!#CP~!#CP31!#CP~!#CP312!#B?{5zu_sw!wo~!wo5!#B;~!#B;31!#B;~!#B;316!wo|Bstore_ok_of_!$fL%!#?K4;ZifyClasses;rew_iff_rev!#O=<of_nat!sqB5mkrel!#Pe8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#jS?0C!#cE;!$<O$I!#XtC0C!#5c9?!s<26BvBase=Z_to_le_bytes!zW}!$4v$9wb!$WY~IXfer4zrn!$`X~!u?$>!$hD%!s+%!#kaF6!ta~!ta$:!ta'okC8!t9r7CatExec6w!y=%!#=j{3w!#Yc~!vG%<i_cst!x$&!y?~!y?'hooks!t=~!t=0!%%p%!t=%H!#8IxArr=!%%w%!$q2|!$:P%sep_p!$nwx4ITac8zsepmar!${-|5zdisj!t,|=!#nE%!wP~IXfer<!u=$_of_rng!t5}7zsep_sb!#;P;3or!#g8<3leb!w0~!#p:$!$yf}ZMem<!#B$$!t4&!#36~ase=!%'k$!#4L&!}~|9!}~%rom!t2}:ROM_LO_ALL!vU}!%/A$!t8%!t4~!t4+HI!#}b8or02!$>{75False!#}_3!s],!xTx!#|f%7in_so!#45y!t1$6!zh$!#lL|>!~C'store!$1&<!$+~&!#`x~!#`x32!#db~!#db32!#db~!#db32!%XY~zu_jal!wq~!wq5!#ek~!#ek32!#ek~!#ek324!$CF~_ZA5S_Ret5ret_s!#4v73a!$&|~!#Mh's_regs_ret!ug~!ug,;!t>&back!#X#79False_ind!$9YH!v@u!$o-=DICTI!%$P~!%$P3MEM!#?4|6t_bit!%0%~t_hold!$Ly~!$Ly-5hideP!we~!we34DONE!uT~!uT1L_LD!%;]}7zu_op32!#n%M!$+M~!$+M269!#i8~!#i82!t<~!t<2D!t<~!t<5!$<5$!#BB~!#BB30!#BB~!#BB3!#F+~!#F+40!#A9~!#A930!#A9~!#A930!$I,w!%cC&_rest!#9p|7cp_addr!vO}4BaseC!#Wo%arr_exists_R!%{O9x00!#8x|5S_ZAw4S_Uw:uw_entry_s!%Ei<!%qW}4ZSE!%41}8!#Y\$!%\?~7sep_w!%rg~!u;$w_ob!$:8J4!$:8=3Pol!$^8G7!#VP{:!{m&sub!}#~Base9A_ZCALLOC!t7~Base8A_ZCFRE!%dF}3kA!$|]~kA!$~i~kA2!#QR~Base4T_ZW!u9w!#`X&m!sJ$L!t1~@!#nx&!t9&1!t:~!t:%32!t:~!t:+C!#c%$_!$ru%tran!$t,~;outside_!%uQy!t5&Eranges_within_!tC&!t?~=!t?0!#5$~ase>!#on%!{\~!{\&8disj!wr$!#3$~ase?!$+>&!uJ~4IMem=!$&-$!t5'!uM~!uM&!$&/$!uM~!uM$?!$&%&!t7~4ZArr?!$&&&!t7~!#B9,ob_u!#;B}F!%=9~6t_la!#M1~7t_w!%^d~!t0%nex!u:~4t_lc!t,~t_d!t,~4t_lb!u4~t_d!t,~4t_nx!#R%~!#R%'5uw_f!#NE}9!#NE$!$'8~!#P[&q!#gL~!#gL-=!$Z8$uwret_s!&9N~!&9N/set_win!t>~!t>0<sinv_!tC'!x'|5t_ret!$6f<ap!z\~7fp_loo!t0x4ZTac9zadd_0_r'I!$M#I5!%^P%odel!&]dyTSet!s'$C!tbP8m_halted!#Gk~ase7DATA!$5-~!$5-$8!t5%E!&'q}3kA!$$r~!$$r%U2B3RA2!t7~!t7,5T_ZE!t9~!t93!#Sg~;!#S`%refl!#i:~!#i:,u32!#i:'!tA~!tA064!tA,!#5=wMem:zu_lwu!%#t~!%#t-08RF_856!$~^~!$~^+08RE!t<~!t<5D!t<~!t<5!vh$!$xy~!$xy+!vh'!t<~!t<1D!t<~!t<5!vh%4!vh~!vh54!vh~!vh5!%DTxZStep5zu_op!wp~!wp58!wp~!wp58!wp~!wp58!vh~!vh492!vh~!vh4!t<~!t<1D!t<&!#;|z5zu_sd!wo~!wo5!#;w~!#;w39!#;w~!#;w39!$yX|>!#si&!$T<$!wx~!wx3!$6&~!$6&,!wx&!t<~!t<2D!t<~!t<5!vh%!#=/~!#=/2!t<~!t<2D!t<~!t<5!vh%!#<#~!#<#2!t<~!t<2D!t<~!t<5!vh$1!#<#~!#<#2!t<~!t<2D!t<~!t<5!vh%!#:x~!#:x2!t<~!t<2D!t<~!t<5!vh$2!#9h~!#9h32!#9h~!#9h32!#9h~!#9h32!#9h~!#9h32!#9h~!#9h32!%b'~!%b'1463!%EY~!%EY1!t<~!t<3D!t<~!t<5!vh%6!vh~!vh56!vh~!vh5!$Z@~!$Z@1464!$Z@~!$Z@1!t<~!t<3D!t<&!%-Z:7eqb_n!&6vyZStep=mod!%at$!%nr~!%nr44644!xA~!xA54!xA~!xA5!vh~!vh68!vh~!vh58!vh~!vh58!vh~!vh45!#;A~!#;A35!#;A~!#;A35!#;A~!#;A35!#;A~!#;A35!#;A~!#;A35!#;A~!#;A36!#;A~!#;A36!#;A~!#;A360!vh~!vh5!#9h~!#9h36!#9h~!#9h3!#=R~!#=R46!#9h~!#9h36!#9h~!#9h36!#9h~!#9h3!&10~!&102!t<~!t<3D!t<&!%f-;eqb_eq!w0~!w04!%~{~!%~{2!t<~!t<3D!t<&!#J@{6zu_lui!wq~!wq5!#7O~!#7O3!&$+~!&$+2!t<~!t<3!vh%!#7O~!#7O38!#7O~!#7O38!#7O~!#7O39!#7O~!#7O39!#7O~!#7O39!#J9~!#J93!%9n~!%9n24!%9n~!%9n34696!&OWS!&;H~!&;H14!%:H~!%:H34!%:H~!%:H3!t<$!%fb<t!&O9=ltb_ge!wM~!wM5!#;#~!#;#2!%;,~!%;,3!t<~!t<3!vh%!#;#~!#;#2!&Wh~!&Wh3!t<~!t<3!vh$!&90~!&9024!&90~!&903!t<~!t<3!vh%!#;#~!#;#2!&8%~!&8%3!t<$!#O:=_dec!%C516Specif7sum!&l\$!wP~!wP4!%is~!%is24!%is~!%is3!t<~!t<3!vh$!#j8~!#j837!#j8~!#j837!#j8~!#j837!#j8~!#j837!#j8~!#j837!#j8~!#j83!%p>~!%p>34!%p>~!%p>34!$1i~!$1i472!#A|~!#A|32!#A|~!#A|32!#A|~!#A|3!$5S~!$5S37!$5S~!$5S373!$sR~!$sR+6L_EXIT!&_k~!t:'C3FXG2U23w!'YF~4Base3BUFC<!uI~!uI/5RA_C1!t=~!t=62!ww~!ww5cxc!&06;:comparison!'2{=!sL/!#ng,P!#FS'Pos3Pos3eqb!'Kh|4ictx01!%2F~!%2F-3M2e!y,~!y,17ra_site!y/~!y/45fp_u!%ed~ainv!wt~!wt02M!u@~2Wm!#5I|!+2X&5e_mem!xo~!xo4:!+NP%_u!#4?~!#4?39u2_tail_s!tD~!tD5ainv_recx!tD~!tD42Wv!t=~!t=46u2reg!vv~!vv53M2v!#5}~!#5}/6L_TAIL!#CP~!#CP&!$X;%5!$xR~!$xR35!$xR~!$xR359!#?o~!#?o4Kra!#rQS2!xZ~!xZ3!$;j~!$;j,!$y=&6!$aY~!$aY266!&n|<4negb!#Kv~!#Kv'9u2_exit_s!}y~!}y5!$jb~!$jb25!$~\~!$~\3596!&u/'4Bool!s'$=negb_true_iff!#GW~!#GW/KRL!t:~!t:3X!#GR~!#GR3PCALLI!#LJ~tx00!#K6~!#K60pc!#K6~!#K67:M2v_nonneg!tE~!tE5!+1z$_cxc!tE~!tE48fp_u2!+3C~!#5@5!%F,~!%F,35!%F,~!%F,35!%F,~!%F,35!%F,~!%F,35!%F,~!%F,3!t<~!t<2!vh%8!vh~!vh58!vh~!vh58!#;7~_ZA9S_!&Tc%9i!s-%_!'1|~!'&_$!&]~%entry!#Qt~!#Qt5_krl!tA~!tA:!#Ui~!#Ui35u2_kw!#LE~!#LE24!}8~!}84!t<~!t<2D!t<~!t<5!vh$5!#Uc~!#Uc2!t<~!t<2D!t<~!t<5!vh%!#NR~!#NR2!t<~!t<2!vh%6".

Module S_Ret.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition s_regs_back (cx : ictx) (rc : Z) (R : tree Z) : Prop :=
  zget R kA0 = rc /\ zget R kSP = c_u cx /\ zget R kRA = c_K cx kRA /\
  zget R kGP = c_K cx kGP /\ zget R kTP = c_K cx kTP /\
  zget R kS0 = c_K cx kS0 /\ zget R kS1 = c_K cx kS1 /\ zget R kS2 = c_K cx kS2 /\ zget R kS3 = c_K cx kS3 /\
  zget R kS4 = c_K cx kS4 /\ zget R kS5 = c_K cx kS5 /\ zget R kS6 = c_K cx kS6 /\ zget R kS7 = c_K cx kS7 /\
  zget R kS8 = c_K cx kS8 /\ zget R kS9 = c_K cx kS9 /\ zget R kS10 = c_K cx kS10 /\ zget R kS11 = c_K cx kS11.

Lemma ret_s : forall cx Rb l M MD T rc,
  ctx_ok ROMHI_S cx -> m_halted MD = None ->
  s_regs_ret cx rc Rb l -> i_frame cx M ->
  (forall R', s_regs_back cx rc R' -> realizes R_segs (zcfg R_segs (c_K cx kRA) (zupd R' []) M MD) T) ->
  realizes R_segs (zcfg R_segs L_RET (zupd Rb l) M MD) T.
Proof.
  intros cx Rb l M MD T rc CX Hh RE FRM K.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  unfold s_regs_ret in RE. icx_cbn. destr_conj RE.
  unfold i_frame in FRM. icx_cbn. destr_conj FRM.
  zkeysb. unfold L_RET in *. pose proof two64_eq as TW64.
  zstep Rfd.                          (* [comment removed for export] *)
  do 13 (zstep Rfd).                  (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zret Rfd.
  lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (K R') end.
  unfold s_regs_back; icx_cbn; zkeys; split_conj; zreg.
Qed.
End FXG.
End S_Ret.

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S Require S_ZAw. Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_ZAw.

Module S_LeaveA.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry.S_Loop S_Ret OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry S_Uw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

Definition L_LCHECK : Z := 93864.    (* [comment removed for export] *)
Definition L_LDT : Z := 93696.       (* [comment removed for export] *)
Definition L_UW_ARGS : Z := 93696.   (* [comment removed for export] *)
Definition L_LNOWIN : Z := 93728.    (* [comment removed for export] *)
Definition L_LRC : Z := 93788.       (* [comment removed for export] *)

(* [comment removed for export] *)
Definition M2 (cx : ictx) (st : ist) : Z := Wm cx st * 134217728 + (c_n cx - t_cin st).
Definition M2e (cx : ictx) : Z := c_W0 cx * 134217728 + (c_n cx - c_cin0 cx).

(* [comment removed for export] *)
Definition fp_call (cx : ictx) : list (Z * Z) := fp_loop cx ++ [(c_w cx, wsz cx)].

Lemma fp_call_widen : forall cx M0 M, mpostL R_segs M0 M (fp_loop cx) -> mpostL R_segs M0 M (fp_call cx).
Proof.
  intros cx M0 M [HA HW]. split; [| exact HW]. intros x Hx. apply HA.
  unfold fp_call, fp_loop in *. cbn in Hx |- *. (first [solve [zkeep_section; tauto] | tauto]).
Qed.

(* [comment removed for export] *)
Lemma mem_u32_lo8 : forall M a e, mem_u32 R_segs M a e -> mem_u8 R_segs M a (e mod 256).
Proof.
  intros M a e H. unfold mem_u32, mem_u8 in *. rewrite le4_split in H.
  pose proof (mem_is_app_l R_segs M _ _ _ H) as H0. rewrite Z_to_le_bytes_1_mod. exact H0.
Qed.

Lemma wsz_facts : forall cx, 0 <= wsz cx <= WIN_SIZE /\ (c_w cx = 0 -> wsz cx = 0) /\ (c_w cx <> 0 -> wsz cx = WIN_SIZE).
Proof. intros cx. unfold wsz, WIN_SIZE. destruct (Z.eqb_spec (c_w cx) 0); lia. Qed.

(* [comment removed for export] *)
End FXG.
Ltac fp_call_frame HP0 :=
  lazymatch type of HP0 with mpostL ?segs ?M0 ?M ?fp =>
    let HST := fresh "HST" in let HAG := fresh "HAG" in
    pose proof (mpostL_stable segs M0 fp ltac:(ranges_ok_tac)) as HST;
    change (framed (fun X => mpostL segs M0 X fp) M) in HP0; rename HP0 into HAG end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition hideP (P : Prop) : Prop := P.

(* [comment removed for export] *)
End FXG.
Ltac zgen :=
  lazymatch goal with
  | |- realizes _ (zcfg _ _ (zupd _ ((_, ?e) :: _)) _ _) _ => let x' := fresh "gv" in set (x' := e); clearbody x'
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition set_win (st : ist) (wh wn : Z) : ist :=
  IST (t_mode st) (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) wh wn.
Lemma sinv_set_win : forall cx st lf cf wh wn,
  sinv cx st lf cf -> c_w cx <> 0 ->
  0 <= wh -> wh <= WIN_SIZE -> 0 <= wn -> wn < WIN_SIZE -> (wh < WIN_SIZE -> wn = wh) ->
  sinv cx (set_win st wh wn) lf cf.
Proof.
  intros cx st lf cf wh wn (R & W & P & Mo) Hw H1 H2 H3 H4 H5.
  destruct st; unfold sinv, set_win, RNG, WIN, PROG, MODE, Wm, tables_live, ctable_live in *; cbn -[Z.add Z.mul Z.sub Z.pow] in *.
  split; [| split; [| split; [exact P | exact Mo]]].
  - destr_conj R. split_conj; try assumption; lia_std.
  - split; [intros E; exfalso; exact (Hw E) | intros _; split_conj; assumption].
Qed.

Section KDefs.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition KRL : Prop :=
  forall (R : tree Z) (M : mem) (rc : Z) (st : ist) (lf cf : Z -> Z),
    s_regs_back cx rc R -> ainv cx st lf cf ->
    (rc mod two64 = 0 -> M2 cx st < M2e cx) -> Wm cx st <= c_W0 cx ->
    e_mem cx fin st lf cf M -> i_frame cx M ->
    mpostL R_segs M0 M (fp_call cx) ->
    realizes R_segs (zcfg R_segs (c_K cx kRA) (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KRX : Prop :=
  forall (R : tree Z) (M : mem) (rc m : Z),
    rc mod two64 <> 0 -> s_regs_back cx rc R -> s_std cx fin M ->
    mem_u32 R_segs M (c_p cx + 8) m -> reach m ->
    mpostL R_segs M0 M (fp_call cx) ->
    realizes R_segs (zcfg R_segs (c_K cx kRA) (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KW : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (rv : Z) (lf cf : Z -> Z),
    c_w cx = 0 -> sinv cx st lf cf -> c_cout0 cx < t_cout st -> t_mode st <= DONE ->
    zget R kA3 = A_ZCALLOC -> zget R kA0 = 0 -> zget R kA1 = WIN_SIZE -> zget R kA2 = 1 ->
    zget R kS0 = c_ob cx + t_cout st -> zget R kS1 = t_out st - (c_osz cx - t_cout st) -> zget R kS2 = 1 -> zget R kS3 = c_p cx ->
    zget R kS4 = c_ob cx + t_cout st ->
    zget R kSP = c_u cx + -288 -> zget R kGP = c_K cx kGP -> zget R kTP = c_K cx kTP ->
    zget R kS6 = 16209 -> zget R kS7 = t_out st -> zget R kS8 = t_hold st -> zget R kS9 = c_n cx - t_cin st ->
    zget R kS11 = c_q cx + t_cin st ->
    (* unpatched: updatewindow's frame holds ra and inflate's s0 .. s4 (p, bits, rv, left, put) *)
    mem_u64 R_segs M (c_u cx + -248) L_UW_RET -> mem_u64 R_segs M (c_u cx + -256) (c_p cx) ->
    mem_u64 R_segs M (c_u cx + -264) (t_bits st) -> mem_u64 R_segs M (c_u cx + -272) rv ->
    mem_u64 R_segs M (c_u cx + -280) (c_osz cx - t_cout st) -> mem_u64 R_segs M (c_u cx + -288) (c_ob cx + t_cout st) ->
    s_std cx fin M -> st_at R_segs cx st M -> strm_at R_segs cx st M ->
    mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
    mpostL R_segs M0 M (fp_call cx) ->
    realizes R_segs (zcfg R_segs T_ZW (zupd R []) M MD) T.
End KDefs.

Section Leave.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).
Hypothesis CX : ctx_ok ROMHI_S cx.
Hypothesis Hh : m_halted MD = None.
Hypothesis Hfin : forall i, 0 <= i < c_n cx -> 0 <= fin i < 256.
Hypothesis OBLOW : c_ob cx + c_osz cx <= c_u cx - FRA.   (* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_spec_s.
Hypothesis ADLER : adler32_spec_s.

Hypothesis HKRL : KRL cx fin MD T M0.
Hypothesis HKRX : KRX cx fin MD T M0.
Hypothesis HKW : KW cx fin MD T M0.

(* [comment removed for export] *)
Local Ltac open_leave CX SI st HP0 :=
  pose proof SI as SI'; dand SI' as (RNG_ & WIN_ & PROG_ & MODE_);
  match goal with H : MODE _ _ _ _ |- _ => pose proof (reach_bounds _ (proj1 H)) as Hmb end;
  pose proof CX as CXc; open_cx CXc;
  (* [comment removed for export] *)
  repeat match goal with H : 0 <= c_K _ _ |- _ => clear H | H : c_K _ _ < _ |- _ => clear H end;
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext];
  icx_cbn;
  match goal with H : RNG _ _ _ _ |- _ => unfold RNG in H; icx_cbn; cbv [N_CODES N_LENS] in H; destr_conj H end;
  match goal with H : PROG _ _ |- _ => unfold PROG, Wm in H; icx_cbn; dand H as (PR1 & PR2 & PR3) end;
  zkeysb; unfold L_LCHECK, L_LDT, L_UW_ARGS, L_LNOWIN, L_LRC, L_LEAVE, L_UW, L_UW_RET, L_UW_CALL, L_RET, L_MEM, T_ZW, L_ZB in *;
  cbv [A_ZCALLOC A_ZCFREE A_ADLER32] in *; pose proof two64_eq as TW64;
  pose proof (proj1 (wsz_facts cx)) as Hws0; cbv [WIN_SIZE] in Hws0;
  unfold fp_call, fp_loop in HP0; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE] in HP0; cbn [app] in HP0.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma leave_rc_s : forall Rb l M st rv lf cf,
  sinv cx st lf cf ->
  zget_l Rb l kSP = c_u cx + -240 -> zget_l Rb l kGP = c_K cx kGP -> zget_l Rb l kTP = c_K cx kTP ->
  zget_l Rb l kA0 = c_u cx -> zget_l Rb l kA1 = 0 -> zget_l Rb l kS0 = c_p cx -> zget_l Rb l kS2 = rv ->
  zget_l Rb l kS9 = c_n cx - t_cin st -> zget_l Rb l kS3 = c_osz cx - t_cout st -> zget_l Rb l kS7 = t_out st ->
  s_std cx fin M -> st_at R_segs cx st M -> strm_at R_segs cx st M ->
  mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
  mpostL R_segs M0 M (fp_call cx) ->
  realizes R_segs (zcfg R_segs L_LRC (zupd Rb l) M MD) T.
Proof.
  (* the UNPATCHED join of the leave tail (0x16e5c): the totals, the check call, then the
     data_type and return-code block as one straight block, to L_RET. *)
  intros Rb l M st rv lf cf SI Lsp Lgp Ltp La0 La1 Ls0 Ls2 Ls9 Ls3 Ls7 STD SAT STRM Hlens Hcodes HP0.
  pose proof STD as STD0. open_std STD. open_leave CX SI st HP0.
  fp_call_frame HP0.
  pose proof FRM as FRM'. unfold i_frame in FRM'. icx_cbn.
  dand FRM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q120 & Q112 & _ & _ & _ & _ & Q56 & _ & _ & _ & _ & _ & _).
  (* the return block, as in the patched walk *)
  assert (RET : forall RQ Mq rc,
    zget RQ kSP = c_u cx + -240 -> zget RQ kGP = c_K cx kGP -> zget RQ kTP = c_K cx kTP -> zget RQ kS5 = rc ->
    hideP (rc mod two64 = 0 -> cin <> c_cin0 cx \/ out <> c_osz cx - cout) ->
    i_frame cx Mq -> e_mem cx fin (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf Mq ->
    mpostL R_segs M0 Mq (fp_call cx) ->
    realizes R_segs (zcfg R_segs 94056 (zupd RQ []) Mq MD) T).
  { intros RQ Mq rc Qsp Qgp Qtp Qs5 PRG FRMq EMq HAGq. zkeys.
    eapply (ret_s cx RQ [] Mq MD T rc CX Hh).
    - unfold s_regs_ret; icx_cbn; zkeys; split_conj; zreg.
    - exact FRMq.
    - intros R9 HB. icx_cbn.
      eapply (HKRL R9 Mq rc (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf HB).
      + dand SI as (X1 & X2 & X3 & X4). split; [exact X1 | split; [exact X2 | exact X4]].
      + intros Hrc. unfold hideP in PRG. specialize (PRG Hrc). unfold M2, M2e, Wm; icx_cbn. clear HKRL HKRX HKW.
        destruct PR3 as [PR3 | [PR3 _]]; lia.
      + unfold Wm; icx_cbn. clear HKRL HKRX HKW; lia.
      + exact EMq.
      + exact FRMq.
      + exact HAGq. }
  pose proof CST as CST'. unfold i_cst in CST'. icx_cbn. dand CST' as (_ & _ & _ & Cp16 & _).
  pose proof (mem_u32_lo8 _ _ _ Cp16) as Cp16b. cbn [Z.modulo Z.pos_div_eucl] in Cp16b. clear Cp16.
  (* the totals *)
  destruct (mem_wr_u64_exists_R M (c_u cx + 16) ltac:(eapply mem_wr_sub; [exact Wstk | lia | lia])) as (ti & Hti & Rti).
  destruct (mem_wr_u64_exists_R M (c_u cx + 40) ltac:(eapply mem_wr_sub; [exact Wstk | lia | lia])) as (to & Hto & Rto).
  destruct (mem_wr_u64_exists_R M (c_p cx + 48) ltac:(eapply mem_wr_sub; [exact Wp | lia | lia])) as (tt & Htt & Rtt).
  zstep Rfd.                          (* ld s1,56(sp): in *)
  zstep Rfd. zgen.                    (* subw a3,s1,s9: in - have (only stored in the totals) *)
  tstep1 Rfd.                         (* subw a2,s7,s3: out - left *)
  zsetreg (out - (c_osz cx - cout)) ltac:(first [lia | rewrite swrap32_small by lia; lia]).
  zstep Rfd. zgen.                    (* ld a4,16(a0): total_in *)
  zstep Rfd. zgen.                    (* ld a5,40(a0): total_out *)
  zstep Rfd. zgen. zstep Rfd. zgen.   (* zero-extend in - have *)
  zstep Rfd. zgen.                    (* add a4,a4,a3 *)
  zstep Rfd. zstep Rfd. zext32.       (* zero-extend out - left *)
  zstep Rfd. zgen.                    (* add a5,a5,a3 *)
  tstep1 Rfd.                         (* sd a4,16(a0) *)
  tstep1 Rfd.                         (* sd a5,40(a0) *)
  zstep Rfd. zgen.                    (* ld a4,48(s0): state total *)
  zstep Rfd. zlit.                    (* lbu a5,16(s0): wrap *)
  zstep Rfd. zgen.                    (* add a4,a4,a3 *)
  zstep Rfd. zlit.                    (* and a5,a5,4 *)
  tstep1 Rfd.                         (* sd a4,48(s0) *)
  zbr Rfd false.                      (* beqz a5: wrap & 4 is set *)
  (* a worker: the return-code test at 0x16f5c, as the patched FIN (the same address and registers) *)
  assert (FIN : forall RJ Mj (j : Z),
    zget RJ kSP = c_u cx + -240 -> zget RJ kGP = c_K cx kGP -> zget RJ kTP = c_K cx kTP ->
    zget RJ kS2 = rv -> zget RJ kA1 = j ->
    hideP (j mod two64 = 0 -> rv mod two64 = 0 -> cin <> c_cin0 cx \/ out <> c_osz cx - cout) ->
    i_frame cx Mj -> e_mem cx fin (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf Mj ->
    mpostL R_segs M0 Mj (fp_call cx) ->
    realizes R_segs (zcfg R_segs 94044 (zupd RJ []) Mj MD) T).
  { intros RJ Mj j Rsp Rgp Rtp Rs2 Ra1 PROGRESS FRMj EMj HAGj. zkeys.
    destruct (Z.eq_dec (j mod two64) 0) as [Ej|Ej].
    - zbr Rfd true.
      zstep Rfd.
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (RET R' Mj rv) end;
        [ zreg | zreg | zreg | zreg | intros Hrc; exact (PROGRESS Ej Hrc) | exact FRMj | exact EMj | exact HAGj ].
    - zbr Rfd false.
      zstep Rfd.
      zstep Rfd.
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' _ _) _ => apply (RET R' Mj (-5)) end;
        [ zreg | zreg | zreg | zreg | intros Hrc; exfalso; revert Hrc; cbv; discriminate | exact FRMj | exact EMj | exact HAGj ]. }
  (* a worker: the data_type and return-code block 0x16ee0 .. 0x16f58, every value generalised (data_type is
     only stored); the return-code bit a1 is generalised too, and FIN's condition is closed by the case facts *)
  Local Ltac dt_B :=
    zstep Rfd; zgen;                  (* lw a2,104(s0) *)
    zstep Rfd; zgen;                  (* lw a3,8(s0) *)
    zstep Rfd; zgen;                  (* lw a4,12(s0) *)
    zstep Rfd;                        (* lui a5,0x4 *)
    zstep Rfd; zgen;                  (* xor a6,s1,s9 *)
    zstep Rfd; zgen;                  (* xor a7,s7,s3 *)
    zstep Rfd; zgen;                  (* add a1,a1,-4 *)
    zstep Rfd; zgen;                  (* seqz t0,s2 *)
    zstep Rfd; zgen;                  (* addw t1,a5,-193 *)
    zstep Rfd; zgen;                  (* or a6,a6,a7 *)
    zstep Rfd; zgen;                  (* addw a7,a5,-185 *)
    zstep Rfd; zgen;                  (* addw a5,a5,-190 *)
    zstep Rfd; zgen;                  (* seqz a1,a1 *)
    zstep Rfd; zgen;                  (* seqz a6,a6 *)
    zstep Rfd; zgen;                  (* or a1,a1,a6 *)
    zstep Rfd; zgen;                  (* snez a4,a4 *)
    zstep Rfd; zgen;                  (* xor a6,a3,t1 *)
    zstep Rfd; zgen;                  (* xor a7,a3,a7 *)
    zstep Rfd; zgen;                  (* xor a3,a3,a5 *)
    zstep Rfd; zgen;                  (* sll a4,a4,0x6 *)
    zstep Rfd; zgen;                  (* seqz a5,a6 *)
    zstep Rfd; zgen;                  (* seqz a6,a7 *)
    zstep Rfd; zgen;                  (* seqz a3,a3 *)
    zstep Rfd; zgen;                  (* add a2,a4,a2 *)
    zstep Rfd; zgen;                  (* sll a5,a5,0x7 *)
    zstep Rfd; zgen;                  (* or a3,a6,a3 *)
    zstep Rfd; zgen;                  (* add a2,a2,a5 *)
    zstep Rfd; zgen;                  (* sll a3,a3,0x8 *)
    zstep Rfd; zgen;                  (* add a2,a2,a3 *)
    zstep Rfd; zgen;                  (* and a1,a1,t0 *)
    tstep1 Rfd.                       (* sw a2,88(a0) *)
  Local Ltac to_fin FIN FRMx HAGx :=
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ => eapply (FIN R' Mx) end;
    [ zreg | zreg | zreg | zreg | zreg | unfold hideP | exact FRMx
    | unfold e_mem; icx_cbn; split_conj; assumption | exact HAGx ].
  Local Ltac dt_A :=
    zstep Rfd; zgen;                  (* lw a2,104(s0) *)
    zstep Rfd; zgen;                  (* lw a3,8(s0) *)
    zstep Rfd; zgen;                  (* lw a4,12(s0) *)
    zstep Rfd;                        (* lui a5,0x4 *)
    zstep Rfd; zsetreg 0 ltac:(symmetry; apply Z.lxor_nilpotent);   (* xor a6,s1,s9: in = have *)
    zstep Rfd; zsetreg 0 ltac:(symmetry; apply Z.lxor_nilpotent);   (* xor a7,s7,s3: out = left *)
    zstep Rfd; zlit;                  (* add a1,a1,-4 *)
    zstep Rfd; match goal with H : _ mod 18446744073709551616 = 0 |- _ => zsetreg 1 ltac:(rewrite H; reflexivity) end;   (* seqz t0,s2 *)
    zstep Rfd; zlit;                  (* addw t1,a5,-193 *)
    zstep Rfd; zlit;                  (* or a6,a6,a7 *)
    zstep Rfd; zlit;                  (* addw a7,a5,-185 *)
    zstep Rfd; zlit;                  (* addw a5,a5,-190 *)
    zstep Rfd; zlit;                  (* seqz a1,a1 *)
    zstep Rfd; zlit;                  (* seqz a6,a6 *)
    zstep Rfd; zlit;                  (* or a1,a1,a6 *)
    zstep Rfd; zgen;                  (* snez a4,a4 *)
    zstep Rfd; zgen;                  (* xor a6,a3,t1 *)
    zstep Rfd; zgen;                  (* xor a7,a3,a7 *)
    zstep Rfd; zgen;                  (* xor a3,a3,a5 *)
    zstep Rfd; zgen;                  (* sll a4,a4,0x6 *)
    zstep Rfd; zgen;                  (* seqz a5,a6 *)
    zstep Rfd; zgen;                  (* seqz a6,a7 *)
    zstep Rfd; zgen;                  (* seqz a3,a3 *)
    zstep Rfd; zgen;                  (* add a2,a4,a2 *)
    zstep Rfd; zgen;                  (* sll a5,a5,0x7 *)
    zstep Rfd; zgen;                  (* or a3,a6,a3 *)
    zstep Rfd; zgen;                  (* add a2,a2,a5 *)
    zstep Rfd; zgen;                  (* sll a3,a3,0x8 *)
    zstep Rfd; zgen;                  (* add a2,a2,a3 *)
    zstep Rfd; zlit;                  (* and a1,a1,t0 *)
    tstep1 Rfd.                       (* sw a2,88(a0) *)
  pose proof SAT as SAT'. destruct SAT' as [Hmode SREST']. unfold st_rest in SREST'. icx_cbn. dand SREST' as (Hlast & Cfl & _).
  pose proof STRM as STRM'. unfold strm_at in STRM'. icx_cbn. dand STRM' as (_ & _ & Sno & _ & Shold & Sbits).
  destruct (Z.eq_dec out (c_osz cx - cout)) as [Ecout|Ecout].
  - (* out = left: no check call *)
    zbr Rfd true.                     (* beq s7,s3 *)
    destruct (Z.eq_dec cin (c_cin0 cx)) as [Ecin|Ecin]; [destruct (Z.eq_dec (rv mod two64) 0) as [Erv|Erv]|].
    + rewrite Ecin in Ls9. rewrite Ecout in Ls7.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd.
      zstep Rfd. zsetreg 0 ltac:(symmetry; apply Z.lxor_nilpotent).
      zstep Rfd. zsetreg 0 ltac:(symmetry; apply Z.lxor_nilpotent).
      zstep Rfd. zlit.
      zstep Rfd. match goal with H : _ mod 18446744073709551616 = 0 |- _ => zsetreg 1 ltac:(rewrite H; reflexivity) end.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zlit.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zgen.
      zstep Rfd. zlit.
      tstep1 Rfd.
      to_fin FIN FRM HAG. intros Hj _. exfalso. revert Hj. cbv. discriminate.
    + dt_B. to_fin FIN FRM HAG. intros _ Hrv. exfalso. exact (Erv Hrv).
    + dt_B. to_fin FIN FRM HAG. intros _ _. left. exact Ecin.
  - (* out <> left: the check call (adler32: the uncompress state has flags 0) *)
    zbr Rfd false.                    (* beq s7,s3 *)
    assert (Hf0 : flags = 0).
    { dand MODE_ as (_ & Mf & _). icx_cbn.
      assert (Hn1 : flags <> -1) by (intros E; destruct (Mf E) as [_ Hc]; clear Mf HKRL HKRX HKW; lia).
      clear Mf HKRL HKRX HKW. lia. }
    rewrite Hf0 in Cfl.
    lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mx _) _ =>
      destruct (mem_wr_u64_exists_R Mx (c_p cx + 40) ltac:(eapply mem_wr_sub; [exact Wp | lia | lia])) as (ck & Hck & Rck) end.
    zstep Rfd.                        (* ld a1,24(a0): next_out *)
    tstep1 Rfd.                       (* lw a4,28(s0): flags *)
    zstep Rfd.                        (* ld a0,40(s0): check *)
    zstep Rfd. zsetreg (c_ob cx + cout - (out - (c_osz cx - cout))) ltac:(lia).   (* sub a1,a1,a3 *)
    zbr Rfd true.                     (* beqz a4: adler32 *)
    clear Cfl.
    lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mx _) _ =>
      destruct (mem_wr_arr_exists_R Mx (c_ob cx) (c_osz cx) Wob ltac:(lia) ltac:(lia) ltac:(lia)) as (fo & HOB & Hfo) end.
    lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mx _) _ =>
      pose proof (mem_arr_sub R_segs 1 Mx (c_ob cx) (c_osz cx) fo (cout - (out - (c_osz cx - cout))) (out - (c_osz cx - cout)) HOB ltac:(lia) ltac:(lia) ltac:(lia)) as Hsrc end.
    replace (c_ob cx + 1 * (cout - (out - (c_osz cx - cout)))) with (c_ob cx + cout - (out - (c_osz cx - cout))) in Hsrc by lia.
    zstep Rfd.                        (* jal adler32 *)
    lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?lc) ?Mx _) _ =>
      eapply (ADLER R' lc Mx MD T ck (c_ob cx + cout - (out - (c_osz cx - cout))) (out - (c_osz cx - cout)) (out - (c_osz cx - cout)) (c_u cx + -240) _
                (fun j => fo (cout - (out - (c_osz cx - cout)) + j)) Hh) end;
      try zreg.
    all: lazymatch goal with
         | |- forall M' : mem, _ => idtac
         | |- _ => cbv [FR_AD]; first [ reflexivity | exact Hsrc | assumption | rewrite Z.mod_small by lia; reflexivity
                         | eapply mem_wr_sub; [exact Wstk | lia | lia] | intros i Hi; apply Hfo; lia
                         | unfold FRA in OBLOW; lia | lia
                         | match goal with |- ?G => idtac "ADSIDE" G end ]
         end.
    intros M' R' HP. intros. zimps. zkeys.
    clear Hck Hsrc. match goal with H : mem_arr 1 _ _ (c_ob cx) (c_osz cx) fo |- _ => clear H end.
    apply mpost_mpostL1 in HP. cbv [FR_AD] in HP. zreattachL HP.
    zstep Rfd.                        (* mv a1,a0 *)
    tstep1 Rfd.                       (* sd a0,40(s0) *)
    zstep Rfd.                        (* ld a0,120(sp) *)
    tstep1 Rfd.                       (* sd a1,96(a0) *)
    zstep Rfd.                        (* ld a1,112(sp) *)
    dt_B. to_fin FIN FRM HAG. intros _ _. right. exact Ecout.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma leave_uwret_s : forall Rb l M st rv uwret lf cf,
  sinv cx st lf cf ->
  zget_l Rb l kSP = c_u cx + -240 -> zget_l Rb l kGP = c_K cx kGP -> zget_l Rb l kTP = c_K cx kTP ->
  zget_l Rb l kA0 = uwret -> (uwret = 0 \/ uwret = 1) -> zget_l Rb l kS2 = rv ->
  zget_l Rb l kS0 = c_p cx -> zget_l Rb l kS6 = 16209 -> zget_l Rb l kS7 = t_out st ->
  s_std cx fin M -> st_at R_segs cx st M -> strm_at R_segs cx st M ->
  mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
  mpostL R_segs M0 M (fp_call cx) ->
  realizes R_segs (zcfg R_segs L_UW_RET (zupd Rb l) M MD) T.
Proof.
  (* the UNPATCHED return of updatewindow (0x16e0c): 0 reloads have / left / flush and joins the
     leave block (leave_rc_s); 1 sets mode MEM (s6 + 1) and returns Z_MEM_ERROR through KRX. *)
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#,xDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4p'5g0000S10g000]S11O1g001;S12g001[S13g002;S14Q11O2S15!sH$2`S16g004=S17Q11!s%+pB1000!s2/g005]S18p,2cxf4f1f0O4g007<S19Q11g007VS1:f8f7g0097S1;O3g00:US1<g00;2S1=!sd$!tI$<PS1>g00<nS1?Q!s%'g00=SS1@Q!s%$g00>8S1AO1O1S1BO1S1CO1S1D!s7%EO1S1FO1S1GO2S1HO3Q!tY$Q1:f9f8g00>]S1I!tT$@;S1J!tL$Q1IO2S1K!sT/:f9g00AYS1LO3Q!sO+LO2S1M!sO/;f:g00C7O3f6!s~$DUS1N!sF%!un$DoS1O!sX'!s8$EMS1PQ!u;$3O2!sq,=f<g00EkS1QO3f9!t4/>f=g00GIS1R!t3$HgS1S!vY&!sN/?f>g00JES1TO3Q1P!vT$!vk+@!s+1@Q1C!vV%UO1S1VO1!s$'S1W!s/'X!t,/@f?g00KcS1Y!tU$MAS1Zf=O1!s4$NaS1[!tc$p,3finf?!s=$PGS1\g00QfS1]!yC%?f@!yA$SRS1^Q!s<'@fA!s<$U3S1_!u3$?Q!xY'`Q1]fBQ1<Q!un+!sH'!uR5!sZ&aO1S1bO1S1c!uD'dO1S1eO2S1fg00VTf>O6Q!t;,!sb,gO1S1hQ1]fC!tCGc!vZ,!sf%iO2S1jg00X5f>O6g00YWS1k!ub%M0fDg00[9S1l!x3'4f5Q!v\1EO3f1Q!sZ-FQ!sU2!vY,FfGO4f7Q1\!s9+GfH!vl$\iS1mg00^MS1ng00_oS1og00aQS1pfIO1O1Q1nQ!s:$c7S1qQ1]fI!uk$!}S'Q1>!uk-!s%2!vH$rO1S1sO1S1tO1S1uO1S1v!v&'wO1S1xO2S1y!v]1!zK2!sp$zO1S1{O1S1|!vp1}O4!tx'Q!ts+S!#3E+dWS1~!sJ5g00f<S20!sO,g[S21!vf+!sV6i;S22!sV,jYS23!sV4g00l7S24!w3%IO2!s?-m_S25!wO+IO3!sB-o>S26!s[0o!z?'AO1!tQ&10fS27!tQ+12DS2!#6f$O1!y4%O6O1O2!s$1g013bS29Q1]g015DS2:p,2fx!s6%6cS2;g018LS2<fKfJO2fIp,2MDO6p,1TO3f9Q!y$%!v&&JQ1yQ1}O4!s6&K!{m/~!s=+LQ!v|+Q!vw-!sD&MQ!vj+Q!ve-Q!vX'NO2Q!vK-OO3Q!v>'PO2!v92QQ!v4+Q!v/4fLQ!#:'&QfNfMO4Q1m!w>'19kS2!{6%fRfOfNO4S2>!w^,1;IS2?!sF&!x;/1<gS2@!s?0og01>FS2A!su0!wV'Q!wG$Q!wB,Q2;Q2<fUfTO2fS!w810Q2>Q!tF'SO2Q!t9'TO2Q!t/'UfRfQO4g01?eg01A[S2BfV!y/$C<S2Cg01CWS2DQ!s=%!s?$E7S2E!#7_$g01ERfV!}}&AO1O3Q2EQ!#:C&Q2BfW!sZ$G4S2F!#8='!s=+Hd!#:E+g01JSS2GfWO1Q1OO3O2!#>W%!t<'Q!tj+L4!t7$g01MgS2HQ1hg01NCS2IfWO1O2Q2EQ2HQ!s5%!xT${O1S2J!s@'g01OeS2K!sE$!s=,!#:t&vO1S2L!t8$QGS2M!s{%S2N!s~'M!s~+!#3h'!s%%rO1S2OO1S2P!#3g'2S2Q!t--A!s~$RhS2R!s~'S!s~'R!s~+D!s@%T!um$!sb%Of0O2S2Ug01TJS2Vf0Q2KfX!y3%S2WQ2HfVg01Tf!vl%VSf1!~~%PQ1BO1!vn'i201jpB1120!~C1!w5<XF!xF%!uw&!uD%!u'%T!u1'!vj%1<!v;'!uT'!vz%11Q!to&f1!t`&CO1S2X!tc,11i!tc$1g01Z:fWfS!tl:g01[`!zO/]F!{3%WfSO3!u;<^l!u;&Hg01`^!ts%XO2S2Y!wd4b@S2Z!wd'[!uV$Z!xa/!s%/w!#9@,2\O1S2]!vmBcc!tX&[Q2V!t$1!sg%^O1S2_O2S2`!sm>eS!sm&Y!ss'EQ2`Q2Vg01gFS2a!uY%_!xMDhi!t^,!si&Q!sd&!uf6!s%A@!#@u&2bO1S2cO1S2dO1S2eO1S2fO1S2g!#<k-!|4,!tq-!#3F-!tq%jZ!#3C-!s:%lKO3O2Q2`!s\%!yD1O2f0!sE%!xI+!to+!}j+?Q!#Ep&S2h!x3,iO1S2j!yx'2!xm$!s2$!~P-!#FC&2k!u-$,2CXg01n;g01o\S2!#B'%2!#8u,21DQ!s>+S2m!#8V+22fS2n!#9i%!#8T%24G!sT/o!|Y'!#8O8[fZO2fY!#8O3mQ!s~+Q2o!t[+!v0$<g025iS2p!sG'1P!{3$S2qO2!#C#+O2S2r!tz'!s_%!#CD-!#BR3!xf%sO1S2t!v@%uO1S2vO1S2wO2S2x!ykU!s%R2^!tG%y!yy21S2z!s3/{O1S2|!sK3!s$1S2}O1S2~O2S30!u},VQ1O!#@A+O2S31!vB3!#IM>!s%2BO1S32!t=$33O1S34O1S35O1S36!tY-37O2S38Q!wy+O2S39!tF0!#@^%!#@Y'O2S3:!sH0O!#@l+O2S3;!uJ/!s@+Q1PQ2zO1S3<O2S3=!uR2!#A`5O2S3>!th1?!vM2!#CQ'O2S3@!u,81!sH-A!sH/!s@+!th$yO1S3BO2S3C!th3!#D]52S3D!{603E!v032!sC-F!sy3!#E:+]O2!uY1G!so1g027HS3H!sH-I!sH/!s@+!vV1J!sl48iS3K!sH-L!sl0K!uZ8M!x80_!|tL@Q1s!yu%NO!{k;3OO2S3P!tT0!x?2Q!sC3!vF/R!sC+!#UF%!#XC&;!#3q/3S3S!sP1g02:K!sU'g02:iO2S3T!#PD&A!tn$2Q3TO3S3U!sb&!xH-3TO2S3VO1!v6&3T!#4+Y2}!v;;!s$/S3WO2S3X!tc$!tY21KO2S3Y!tY+1KQ!sT%Z!sT8MO2S3[!sT,M!sT&\!sT8!vn'RO2S3]O2S3^!uj,]!sa&_!sa>g02<GO2S3`O2S3a!sc,`!sc&b!tF@QO2S3cO2S3d!sa,c!sa&e!tFA=eO2S3fO2S3g!sc,f!sc&h!scA?CO2S3!y+$j!sc,i!sc&k!scA@aS3lO2S3mO2S3n!sf,m!sf&o!uk@!yr$pO2S3q!sa,p!sa&r!sa@YO2S3sO2S3t!sa,s!sa&u!u+AB?O2S3vO2S3w!sc,v!sc&x!scAC!y3$yO2S3z!sc,y!sc&{!scAE;O2S3|O2S3}!sc,|!sc&~!sc+!s`5FZO2S40O2S41!s`+40!s`%42O!#Vo3!s$_!#A\:^f]O2f\!#A\/S43f2g02H9S44g02HUS45Q2rQ44Q45Q30!s/'1!s/'9!s/':!s/';!s/'=!s/'?!s/'@!s/'A!s/'C!s/'E!s/'F!s/'G!s/'I!s/'J!s/'L!s/'M!s/'P!s/'Q!s/'R!s/'S!s/'U!s/&!s5&VQ3X!s81YQ3Z!s81[Q3\!s81^Q3_!s81aQ3b!s81dQ3e!s81gQ3h!s81jQ3k!s81nQ3o!s81qQ3r!s81tQ3u!s81wQ3x!s81zQ3{!s81}Q3~!s8'1Q42Q17!#Z_'0p+02Cp+02BO4!#hN'p+02Jp+02IQ1YO3Q1Zf1!#iv$!#c}+2!sF$O4!#dL-3!s_$!s:14p+02KO4!sb/5p+02LO4Q!#[p&6!ss$p+02HO4!#ZF'7!#ZF,8!#ZF,9!se$!s~'!#Sy%jQ2Bf:O!#Ki+:O1Q!#KW$!{i:p+02Tp+02SO!uC$R!{r0i223HmbpB1122i235MODE_!s5$3i245PROG!s5%4i254WIN!s4%5i264RN!sB&6i274SAT0!s4$7i285STRM!s5%8i294STRM!s4$9i2:3SAT!s3$:i2;3Ls7!s3$;i2<2SI!s2$!u+$EQ!#s7,!s%;g02I1S46Q46!sO@8!#4E&JfS47fFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OGp+03!y[$o!yV137p+036!yV'Q47fG!t&OOG!z/2Q47fH!sjO!tj%6!zL0Q47fI!smO!sk%7!sk4J!smO!sk%8!{j0Q47fK!smO!sk%9!|C,Q47fL!sjO!v/&p+035!|t,Q47fM!soOOG!}M,Q47fN!seO!sc%A!sc+O!seO!uy&!vk'!~W-Q47fP!ssOOGO1S48!#33$48!#3/&!#Uj/OfN!#ho+Q2HfN!#Kp-O!#Km/fM!sQ1M!#KU-O!#Kv6!sX2Q1OfK!sj1K!#Hl,bO1S49O1S4:O1S4;!sb4L!s8/VfLg02LFS4<Q1`!s~$!t$1g02LcS4=!t0$rO1S4>!uc$!sL/g02M@S4?!u@,fMO2S4@fJ!st1J!ub;4?fJQ4@O2!ub-!u%+>Q2{O1S4AfP!#qU&2VfPQ1P!s?&BO2!#Az,!#~%'OQ!#}|,O!#k1+!t05O!#rW+2VfIQ3W!sx-!sL-H!sL-H!tN$|O1S4C!sT9G!sT-GQ!sL;F!sL-F!sL<C!sL-C!sL<B!sL-B!sL<A!sL-A!sL<@!sL-@!sL<?!sL-?!sL<>O2S4D!sO+>!sO1!sL'=O!yC0=!#b\3!#be-aO1S4EO1S4FO1S4G!#P]/4H!sq-46p-0fE!~c$UQ2Hf0Q!sF$2S4IQ45Q45i2=1xi2>1on0112=00031012>0000!sn2DQ!s\'!sR?!uG%<O2S4!#WL1f;O2S4K!s;+!#nf%UQ2Vf0!#Sk/!}v%LO1S4M!uL%!}-$S4O!#es&Op+03=f1!#@Y$V!s4+!#i3%!#f^$!#m3$!wB%!t;1!u|'P!sv0<!sv0!s4$!wu%!sv2O2!s$a!#BI<3Ap+03@O2p+03?!#K=1Qf4!#Ex%!vm%OO2!s6+fQ!#6u-!sM0R!sM/T!#45-!sM,!#6o+V!sd2!s6/fXQ4;!sF2[!s6,Vf]Q!#6J$\!u\$!s]+^Q4=Q4>fa!s=0Q!#64/bO2f_!s[/a!tx94?fc!s`1fO2O2ff!sK+!sQ,Afl!x<$fmQ4B!sF+!#5{'n!#5{-n!#5{-!sp31Ofk!sp%lQ3W!sF8n!sF%o!yG$!sF6q!sF%r!sF;t!sF%u!sF;u!sF%v!sF;x!sF%y!sF;{!sF%|!sF;~!{^'1@!sI:p+01B!sL+C!sL>E!sL+F!sL/!sF+G!s9-p+01I!}F$!sr'6p-0p+01S!#3u>!sS3T!sSF!tN+N!ta5!|Z,11Q!#3m04R!~u%S4R!uL%!s7%!#3p5!sb$PQ2EQ!sQ2!#3K4!#pg1!s%&!|5$!{D$!$+}'+01!{G$p+01cO2!{a0p+01eO2S4SO2S4TQ4?!s8$!~+,O2O2g02M]S4U!s9+S4V!#7%+NQ2VQ4TQ!sF-Q!#hE-!tN+!#6D%!|J&p+01b!tZ0!tC/S4W!$'\%!sR-SO3Q2Vg02O<S4Xp+01i!#5f%1!#5j@!sS$4W!uy$4V!#5j1Yp+01JQ4V!uA&!vf?g!vf'd!vf6!u[$!u}@!se$!ux0dQ!u_4d!t#4gO2!up$Q!uk%k!uk%g02Pm!#Oq%3W!#65$Q1PQ1uO1S4Z!sZ%C!zE+!$3s,2S4!$#E$!s8'g02RPS4\O2O2S4]!#}D,!#nE'1OO3S4^!s>'3!s>/!$F}&2T3S4_Q4^O1!sN44\!sN'!u0$TL!t['3Q4]g02V>!$=m&g02WgS4`Q13!#SA$O2S4ag02XGS4b!#ST%4?!#x^,2qO2S4cQ2qO4Q4`Q4aQ!sO+!#y+/34O1S4d!sL6!#v6'37!sD5!$7u8!sK3!$7|6g02XgS4eQ4aO1O3!s$%S4fO3S4gp-!$J]%!s%34`g02YGS4hg02Z3S4ig02Z_S4j!#Vm$[HS4k!s1%\1S4lQ!s%:g02\PS4m!#A6$nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO2Q!t3$Q!t-$Q4nO2S4v!s4'mO2S4wO3S4xO3g02\oS4yO2S4z!v'$hQ!s/,i!sn1!wg${!s:1oO2S4|Q4xO3S4}O3Q4yO2!sf4|!s[1lQ!uE$2S4~Q!tY$50!s`&S51!tK:lQ4!#iS$!s<0tO2Q4}O3!tG+eQ4h!wk,O3Q12!s8$g02][S52Q11Q!s+-g02^9S53Q11f7O2f4g02^WS54Q11O1O4f2Q!sC%6O2O4f!sb+!s:$5O2S55f3Q!sU+!yB$_5S56!s7$g02_SS57g02`7S58!s;'`bS59g02aAS5:Q5:g02aaS5;g02bAS5<Q!sQ&Q59Q!sG$Q!sB%eS5=!sB7f9O6g02cIS5>!sb:cmS5?!ug%dXS5@Q11Q2bO2S5Ag02e;S5Bg02ebS5C!sA$]O2S5D!uF$fES5EO7O7g02feS5FQ5:O1Q57!t97Q!tP9Q!tK$Q!t'%3OO2S5GQ5BQ!tW%1rO2S5HO4Q5EO7Q!t0^g02gGS5I!t;$!t&%aO2S5JQ5DO3!t@$!t5g!u?&1!u?$K!s}$J!s}&S5L!t$aKg02gjS5M!u7'!$5-%2S5N!u1h!v;/?!t&+O!wc'7O2S5PO3S5Q!vNnKQ5MQ5O!vC+R!u:mAO2S5S!u5&2wO2S5TO3S5U!u5$!s<%~O2S5V!tL+W!tLgH!t''qO2S5X!yu&S!wjnN!uY'gO2S5YO3S5ZQ!}_$hQS5[!sJ$SQ5XO3S5\!tF4<!wmYBQ!sr-<!u2\\Q!v1+!yn%WO2S5]!t$`K!w$0S5^!to_!yH'4dO2!tw&!tlg!{I,_!smYQ!tY0S5`!t\_!#38&S5a!smYZ!v7IL!wP_JQ5A!wH2g02i4!s`7O5O7!s$68!s$5g02iX!si,;O2S5bg02j:f0f2g02jlS5cg02kFS5dg02kfS5eO2S5fQ19Q!s9$lFf0f2O2Q5eO3dg02m2!}F$Of1O3O4S5gi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1pB012Bi2C4__x2!s4$Ci2D4__x3!s4$Di2E4__x4!s4$Ei2F4__x5!s4$Fi2G4__x6!s4$Gi2H4__x7!s4$Hi2I4__p!t0%I!#Et;2Ef7Q2Hf5Q!$JR$Q2HQ3O!#y;$HQ1<f6!s?$!#y@$HQ1!sA&VQ1Of6!sK-!#8}$hf;!sD+!si,7Q2wO2Q2~!s8+>Q2q!s{-<f;f<O2Q4?f9!s@$O!$G['OQ4?f:!#6Z%i!s>,<Q5i!s<$!#Yv$!sT'f:!sI-f:!~3$!sH+4K!sA,;!u$$!sA,J!sA,<f=!s@/D!s@,>f?!s@'45O!#`W5!#U$'!s+Y12B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q4[!$;&+!#N\,!#L',!#T<'!#Ld+!$DD,!#Md&f1p+03Fp+03Tp+03Vp+03^p+03hp+03jp+03lp+03np,5OBLOWOBi2J7__arith!{9$JO4g02mQQ16!$fT-0Q4gO4i2K1M!zH$KS5jQ4g!#Tk$=!$^f&p+04\O!$Kq/o7S5!sm$+04]!$f-4!$52$3TO4S5l!#We'!sX?s!#@n$mQ3]!$dF,!sX>2d!sX%nQ3`!sXI1t!sX%oQ3c!sXI4:!sX%pQ3f!tdJe!sX%qQ3i!sXI33!sX%rQ3m!u>Ju!sX%sQ3p!sXJ!$@6'zO1S5tO1S5uO1S5v!sp%wQ3s!v0JL!sX%xQ3v!tJO4FO1O1S5y!se%zQ3y!voJf!sX%{Q3|!sXJ!v=&|Q40!tqJEO1S5}O2S5~!s@,!sbJvO1S60O2S61Q1O!wVR2O!#rf%62!u'$63g030XS64!soL!x2$!sb$5!ut$iO1S66!tVP|O1S67!tV%8O2S69Q1!{VJ1dO1S6:O2S6;!sC$!$R3;!s%12sO1S6<!#u`,6=!s1,>O2S6?!{BS@Q4EO1S6@!s|+2S6A!#b6/Q!$N9-6B!ygJg!sU%C!t=$aO1S6D!tjU2cO1S6!to$F!tm,G!vS44M!s@%H!tkJ!}y%6I!wD@!tA+!tE&J!u6R!wp%S6KO1S6!~a%6MQ1j!smI35!sX%N!tr4!{]'!|F&!vkL!$XZ$!uF,P!ut:!$k''2S6QO!$p5'!s$O!#i`4!#~'/!$ZM4!s;$!#}}+S6R!s,%S!u%-1S6T!#jM%_p+04^!#<`$]!#jM06Uf0Q5l!v3,^Q!#;g%!s9,_Q!#;H%!s9,`Q!#;%%!s9,aQ!#:b%!s9,bQ!#:C%!s9,cQ!#9|%!s9,dQ!#9]%!s9,eQ!#8~%!s9,fQ!#8_%!s9,gQ!#83%!s9,hQ!#7l%!s9,iQ!#7M%!s9,jQ!#7'0!s@,kQ!#6a%!s9,lQ63Q64!s9/mQ65Q66!s9/nQ!#5$%!s9,oQ6;Q6?!s9-50Q6AQ6B!s9/1Q6CQ6D!s9/2Q6GQ6H!s9/3Q6IQ6J!s9/4Q!|,&!s9,5Q6NQ6!u4/56Q6PQ6QO4p+020!$<<0!$EE+p+02Hp+02Gp+02Fp+02Ep+02Dp!$E}'p+02Ap+02@p+02?p+02>p+02=p+0!$AT$;p+02:p+029p+028p+02!t2$6p+025p+02!$=%$57!$zY,!ty,8!}B/!$`n,p+02HO2O4S6!#tU'g032<S6W!sa,!~$/4>O2S6X!#rM2!sl%!#3T3!sd31PQ2dO1S6YO2S6ZQ!$``-p+02G!sl0!tR;1PQ1tO1S6[O2S6\!#rc2!sl2!tZ2!#3l-2fO1S6]O2S6^p+02F!#4v&!tH2!sZ0uO1S6_O2S6`p+02E!#4F0!#3v4!#31&5:p+059O2!s~$!#311af0Q6V!tF,9Q!w&6IO2!z>/:Q!v`6!sJ%!sn+;Q!v>6J!sn1<Q!ut%J!s_/=Q!uU%JO4!#w+-5;!$'M,!s6&!%9F&!uq>Ap+05!$07$5!$070p!}8$!su+<!t,$g033]S6b!s;&=Q1!#u|&1!vc$Cp+05BQ4EO3S6cf0O3i2L5uwretpB012LS6dp!}X$1Of0O6!sc0B!t_$!sc&e!t>'49S6f!u/%5e!u2%!t8,!u9%,2MDp,1Tg035^S6gg036AS6h!zK&i!v$$!#9J1!#9Y7!#9e1?Q2L!#9S-!s$=S6jQ44g036_S6kQ6iQ6jO2dO3S6lg037BS6mQ6gQ6h!#@w%n!tb$bO1S6oQ44Q6kQ6nQ6o!s[&p!sS$nQ1O!sC,1O!sC&q!sp&!#Cr$rQ4Z!sK'rQ4Z!sK&sg0384S6tg039bS6ug03;PS6vp,2Hhg03=>S6w!#Zm$!x4&5dg03=\g03>9S6xf!$[k$Q6xQ1O!$@_$2S6yQ5eO3i2M1z!x@$MQ5fQ!xY$6g03>YS6z!#=gA@Q!#=P&{!va/!xC;!uc$!x18!wq11@!t86!s/&FO1!s$IS6|!vj'iQ6|!vj$Q!wT,`!wT-`!w/&}!wT'cO1S6~!tw$EO1S70!sS'~Q70!sp%!#6$'g03@<g03Ajg03CX!wZ$Q!wU&HQ11!~b,BQ1<f0!sh$!#=T-!wB&!sY%5~!sY1f0!sQ5fFQ1<Q1H!sp$g03EFS7!$#@/GQ70Q5}Q5c!tT$<!s8%O2O2O5O6!~>11!#qK%3S72p+05:!xk$FoS73!xk6!xe+{O1S74O1S75!w7'!s{$Q4`Q15Q4bQ14Q11Q4E!u60+05BO3S76!y/Q!xu/@!s83!$q%<!s$/S77!x},77!x}&!xz%PQ6!xU$8!y&,78!yG0~Q4>!xr,4>!yG%79!#953QO2S7:g03HRg03J@g03Kn!y&$f7g03M\S7;!|c8!vf,S7<!vi%2tg03OCS7=!u&$:O2S7>Q7:Q!v]3g03OjS7?Q11Q!sH$g03PFS7@Q7:!#dW+!$#t8pO2S7A!$$m1g03QnS7B!s1%RW!sB$>O2S7CQ4~O3Q!sA$Q7CQ4w!$$-'!$$E0!$$=&!$$2-!$#E&f2!s<13Q11f3O2S7D!$#j-!$#v0f!se+O4Q!$#}%!#tAX@!s+$tO2S7EQ5Bg03S@S7F!s<$C!ua,GQ5OO3O!#y&iBQ7E!srhO!#sA07H!suaSQ5M!#u/&<!#@B$!#vzc!vc%AO2!ty$!#x+'OO3S7I!t0+!si?7I!te,4B!te+O7S7J!#o}&Q5bQ5g!#nm$!#na$!#nX$!#nP$!#nH$!#n@$Q!#mC+Hf2!$HI%!$<R%HQ1O!z:%KQ2Hf3f!s<$Vf3!v,$!#jX%4AQ4?f4f5O2S7L!sG$Q7L!th%2S7M!#j0L!$jX$Op+02R!$<z0`p+01hp+020p+04HO7!#hd%2O4Q!#73,!~|'!#6g12tQ7:O4Q76O3S7N!#6^S!#<X1!s55u!#6\>!s$/S7O!#6h,O!#6h-2J!#6`+2J!#6`16[!#6`+6[!sC%!#G|2PO2S7Pg03Scg03UQg03W?!#6]$5Q!#6X7!#6[$4!tm/Q!v_&9Q!#6X%!s|$RQ7PQ!vW4!#6S%!sC%@Q7PQ!#6N:!#6C+vQ50O3S7S!$7q&7T!#5n+S7U!#5q23Q11f!y_$Vf!#6-83Q7DO4S7W!#5i0!#5]e2sO2S7X!#~//!#3WB!#3yb!#5d$X!#5dgS!$&v,B!#4m4!#34df1O2S7YQ7Y!#32%4O2S7ZQ2Hf3!tA$Q!~]Q!$J4+p+02Q!$G@0jp+01lp+044p+04@!~b0!#H\,!{%+!#BK19Q7PO4Q7NO3S7[!~bZ!#HK9!%;L-!s$?S7\!~]-\!#BG14EO1S7]!#BG,]!sH&}!#BG&d!#BG,d!#H;%Og03Xmg03Z[g03\I!#H4D4dO2Q1O!#H,161!sR1f0!sJ-fE!#G~%!sb$!#Gy24dQ60!#Gy/4d!#Gy'!#Gb-^7!#T?%!#7J4c!#`&$7[O3S7^O2S7_Q4eQ15O1S7`!wv$!#]n%!$yW$p+02R!y>$p+02P!#91'Np+02Mp!$zm'p!#^HbOGS7ap+05?p+05=p+05<p+02=!w&'!#JQ$Q7^!x|$!#W1$!#Py$11f0Q1HO!$'t$MS7b!w^,7b!vO'HO2S7c!vF0`4S7dQ7_!sx+2g03aSS7e!t:5O6!tW6g!tR2!%26&gO2S7f!t_,g!sb&7fQ7g!t_&7fO2S7h!#Lz1g!#Xz$9O6Q!ti&gO2Q!t_/g!tZ:a!tZ:aO2S7i!tZ,j!tZ'iQ7j!tZ'iO2S7k!tZ2a!tZ%8!tZ,a!tZ2a!tZ94E!tZ2!#N>'!tT&!wZ'!s>+2!t0&4E!t014E!t092c!t02O!t%3O!sz+2c!sz12c!v`:z!sz2S!u+2S7l!s\'!#aa'7l!t?'!%I|+!ve2zO3S7mp+054!vh,z!vh2z!tb:{!tb0p+05@!t],n!sW%p+05?Q7n!tX%!s4$!tS4{!x:%5!tP,{!tP2{!w0:t!v41!#P}-g03c7S7o!#38%Up!#3=~!#3=3OGS7pO1O2!xi2!#yA/7oQ7a!#f8$!x}'t!x}2t!{':9!uo5!$2%+GQ!tJ<!sK0!tJ149!{E29!w;:d!zI2Z!t=%!xh+q!xh+2MQ7q!zB'Z!t?&!xk12d!xk$2<!xk+2d!uz2dO3O6p+04kp!#n7&9p+04np+04mp+04jOHOCO=!s&&CODi2N3La0pB212Ni2O3Uw0!tm$Of0O1!#fj/!#ga'!#fj,!#f9'!sC%!#f>,6e!sX/!#f+$g03dWS7r!#f1@Q6lQ6mQ6pQ6qQ6sQ6tQ6uQ!#c+%!w+'!%lZ&!#c+%Q6yQ7r!x5/5dQ7rO2!#bf+e7S7s!#\y>SO1S7tO1S7!#Ki'S7v!tt=!#A=7@!#A@0!s8-6!#g^?S7w!#@|,wO2dO3g03fZS7x!#bL,PQ4FO1S7y!#A/,y!#AQ+~!v7+!#A1'!wK'!sw&gFg03i4g03jb!vo0XQ11!#|n5<Q7vQ1hO2!#?r%D!#`#6<!$y[%!t6$!#`+$CO3!#mX$B!#mX0!wf%!#]R:!w?-z!{=%4EQ2kQ2k!wH7!|=%2kO2g03lP!#FT+!sb'!tx42kO4S7{!ss$!#6I$!#FVF!#Fb1@!s><49O1S7!%\sA!s$'S7}!x`-}!#F^-!#aZ+n!#aZ&Q6pQ79!#u70!#\M$~g03mog03o]g041K!xD0!#uc+!#qK'<f0!s`%80Q7~!#5P17~O2S81Q!#;0'g0439!#Fd%A!$g6/Q7~Q4pp+04e!v|$!#QO$!#QJ+3Q11f1O2S82!#Pn+!#NBE!$PZ&7GO3S8!#^v&S84!#N8@!xy$Hf0Q80O2S85!#MJ$!#>?/1S86!#Lv$g044e!$F|%7~g045PS87Q4pO1S88O2S89Q3!s-$:!sL+!{l$S8;!s?&<g046!$J%&2H!#=o$B012=!s4%Q11g046UQ2Hf1f0O2O1i2P1y!sJ$P!sP&89Q8;g047!#8v$!s%2<!s{/!s1:<!sS&!x,$g047Y!tJ+8<Q1<!tJ&4O2i2Q1m!s]$Qi2R1n!s1$RQ7~Q7~Q81Q88Q1hg048`g049ES8=!tY,87Q87!tQ:8=!yR&87f0O1O!$N:$=Q4pQ1h!#:q&hO2O<OBQ38Q38!s;&38O2O!u6$!yR3!yHL!yB$83!$as&!wg$>O3S8?!ya05PO3S8@!ya+A!yaGQ1<Q80!s{&!#Os%37O2S8CO2S8!$Jr$BQ!yi'O4Q8:eO9!vS,!#Zv$7T!s/3!#jX+{Q!$km'!$k-0!#Zx17Vf1Q7WO4S8E!#ZJ`!$gI-BO2S8F!#Y4gQQ5BQ!srM!$c1D!$b,f8F!$`W$8G!#i`/!$`]f!$^-01xO2!#lO,!s}WU!$[[H!$^?<`!uEeO!#6q%H!u@`KQ5MQ8>!#kdG!wn&HQ8>!$]D1!$\y8!#_bXQ3Of!#ki&<f2!}{$f3O!$YT&3!sA+3!$YT+S8I!s;&6!$Y$$8Jf4!$Xl,Q1<f5!xg%!$Xt,5!sg%!$Y>06!s3+5h!sA1!t,%!#<z$K!s>&!%t:$h!tb'Q8K!s4%!$&J$!s$,!$XPRf0!$X/,!$W_5!$W?&4Np+04Pp+04Rp+04TO8!#56$!u+-y!u:+2x!uH3!#SF,!$\N'!t=-!vy$L!s[27~!us/87g049dg04:DS8MQ6h!$WJ$1S8Ng04:gQ4pQ2kO2S8OO2O1S8P!vL+7~Q8PO2S8Q!vO4S8ReQ8Reg04;d!#_x-!#U[+!sc$4S8SeQ8SQ!#7n47UO3S8T!#z077V!#yh/!#7U&U!#7U_8@!#6V/S8V!#jOcM!#xA,8!$qkgYQ5T!}t&!$rm'8X!t$`!#7X%Y!su+Y!#7[C!#5S[!#E8,Z!tdB3!v]$!#4Q+S8[!sXB?!#5'/S8\O7S8]!#4}a8Cf!{6$^!#4o%1O2S8_Q!#4`'5!$g9$4O2S8`!|f$!#3v,4!#3v%aO2S8bQ2VQ8a!$7/&8c!#3{&a!#A,%d!$sk$8e!#3w?!#3q?!|w5p+04Op+04Qp+04Sp+04U!#n_&g04=NS8f!~$,geQ8gg04>m!se$!#O@$7~Q8!si$df1p-0!$kZ/!#vM;|Q4v!$,7'S8h!sP&!s/+!sY9~!%/19!#F'+!#BqC!}mb!{t&!$u]'8i!su'g04@\S8j!szV!#GG-!%$7&1G!#@V-!s};!%/V85O6S8k!s[<!$ty\!tk+>Q4MO1S8l!$yS&!}p+!uaV68!ua-!uc>!u-h1?Q5y!#:`$m!u3h:!u31!wY:6O6!#Ay-!#3tL!s+$Ii2S4__p!#O5$S!|t38^Q!#Ak'qO2!#4@$nQ1N!#>2&<f2!#3q%o!#3S%p!sU%!y|$2Q1Nf5!sU$!#As&3Q8lO2Q8o!#=d$!sU'!wp$!%Ce%!sR/m!sR7:!sR%f6!#A]9!$ru6!%nV$Sf0!#@?,!#4c+>Q34!#o@$~O2S8q!t=$;Q5|O!#E%&!sR+!sH%r!#5SDPp+04V!#5I&!vR&8QQ1H!u]%8r!uc/!sl-!v?$!#Ad$!sW$69!v83!sS/m!sS2;!u%%EQ!u<&Q!u<&!s$'eg04A!%j6%!#6}$3eO7!$s_&g04BkS8sp+05Cg04DKQ7~O1S8tQ8OO3O2g04Ei!#7J'D!#7J-2!#7G87S!#6V1S8u!#6Uo!#6$+Q!#5{lPQ33O1S8vO2S8w!#6-,k!|vYS8x!|h3!|W+!{?'8v!{=$5!{7IS8yf0!{15PQ5yO1S8z!{4+{!zjEQp+04WO6!zj4!z%0!tm$Q8{O2S8|!#aE7!#Zq,!wQ^S!#:;B!#7VU8!#76[!#UV'PQ1sO1S8}!#9K~!t@/6YO2S8~O3S90!u4]!z|-!t|~!$mS$7O1S91!#;D^!st'8z!w+~!w+1]O2O3S92!u%c6>!#=G1!v[Q!#mv'!$vv,93!vj4!s$,!#ceD!}~&Bf0!#96-8!#j\$!sA%Q1<f0Q!{:$!#<m20!z?$!sR5v!sR891!sR7z!s~9]O2S94!sU4!v`$!#Zc+0Q93!s{&!s$,!#eg1!#4Z,!$'[-!t='7~!#;c-!#WL/!uj7!sE-!ur$!sb<v!sb@91!sb?!v246^!#=X/?!uy,!sz/3!sz&!s$,eO8!&ic,Q!#=L$DQ!#=B&3g04GV!#=B'E!#=B-3Q8xQ8yf0Q!#8mFRp+04X!#8m'8|eO7!&jv&!tE&EQ!#>a-IES95!sE%!$,E$Yp+02Xp+02Wp+02Vp!$,Y~2COGS96p+05F!uk+2>f4!#<p0!#?l~!#?lZ!#Oe'9!#?Q]98!#?Q=f3!#?IM99f0!#EO91PQ2c!#GZ+9:!t,$;Q6Z!z}/!#?~/u!sU-;O2S9<!z9ESp+04Y!#@$5!$9E,!to%!tP&Q!tP'9;O2O2S9=!#@8|92!#8|G!#;o5KO1S9>!#8'5!#7{LQ94!#6$->!#6$'!#5x;6^!#3^6>!#3^'eS9?O9!${<-96!~=&F!~=+4Q!~81Zp!~=~!~=5OGS9@p+05G!~8,@f5Q98Q!zk$!yjGTp+04Z!yj+9=eQ!uo4@!uo&G!uo,g04K4S9A!$-N&A!$hS$H!&y<<!#6p+fg04L[Q3O!sF$p+04\O3g04N=S9B!wh'L!&`S-Q2HQ3>!#:t-S9CO2O1S9DeQ9D!s[&38!s[09CO2!~X,1!#^i6!$e`%sO2S9EQ!$V5+9F!sP39E!sY1rO2!sV$!sX+G!#{D;!s/5!sS+9F!%gT4!#{V7!$fC33Q11f4!%g70!s+%5f5!$fG:!#8$C!~\W@!#7S/!~\HOQ5NO3S9H!#LQ/O!#}%`!st&!#~$$zO2S9!$cw+!s}Ba!#m+`!#F4'!%cM$9J!v02!#d8^!v|$!u@L!#oFhA!#oF4!s}f9I!%_t+A!s}4!#L&88[!s@<\!#p#R_!tsBO!#oR1!#d9`!$o;$9J!{P$O3S9!$#^$!$$~'!|y:9!|OB9K!#Lo9O!%\h1!#A_QE!s+$!u&$!s%0!#73$Cf1!#<M'1f!&yS$!#Ka+2!#A}&Q7Z!s9$!$FX%!#=%+4!$#h$8O!$#h&5!sA+9!%Z>3;!#e5$!%YC&!#r$,8!#e5$9!$lu%9!#|D$O!#|f,9L!#eP$9M!#|_+!sg&f9!s\$f9!s[3f9Q!&G=%AO1f:!#A_$N!sf%!uv%9M!sc%HQ9NQ9LO!#N@0!$#{@!#sBC!s+$!%Y_%!#sN9!$O<+!#<L+!#;R'f!#sd+!#s_$p+04Wp+04Yp+04[p+04]O=!#=v$i2T3ZS!%X\$Tf0O1!s=$Tg04O_S9O!#d3$!t4-!v7,!&Lw/4eO:!'8N0!#>`%H!#>`&!'8\>Q!#>u%hp+05IQ1jQ4H!#do055Q!#=H1!#<2-8T!|`%P!#F?+U!#Kze!#69C!#}yD!#}LD!#5#n!#46?!$6t7i!#Z|$Q!#=BG9Q!#5gl9Q!#5g%8>!tZ&4HO2!x5%R!#5oG!#KHF!uNJR!#6AA!$$3V8^Q!$#w$!$#f$8c!s+$e!#4p24!wJ$S9S!#4p%S!#4p4S!}'$h!v?$S9TO2S9U!#4;-8dQ!se%HQ9UQ8a!#4<I!$$@UVp!&:N&Z!#Hs$!#qu&!#3/'1jQ9T!~l,h!~g,I!~g+!~=,!~X,`p+05JQ1fQ4N!#W@05!'X$,!~?~!~?~!~?~!~?Ee!~?%V!{oIV!~?nVQ!%1=-1`O2!~G'N!~G'W!~Gl!uVJW!~G~!~GEeO2S9X!~G&X!~G5X!~G$`!v?$S9YO2S9Z!~G3X!~G&Z!~G~!#>l5!~G5fQ9Y!~G,`!~G,J!~G,!~++O!&n=,!$>;,!}{~!}{r!}G]!#^DI92!}14!|rF2Q7G!$Il4!{3m!{#1!#nW$[!{#&[!{#+!z|%[Q4>!$H3'!zMq!#9i,p+04^!zM+8fQ6^!#Iz%\eQ9\g04Q>S9]!$_T%L!#9=$!%T^%Zf?g04ReS9^!{+&!sc$f9f0g04TLS9_!#a1,4>Q1hQ6]Q4>!$j&$g04UnS9`g04VKS9aQ1<!sK%O2S9b!v<$Q!s<%!s[$O!$1r$!s$$6O7O8!%$y$!|4&L!|4+!tj&O4Q!#F]-51!$+A,9c!#[CA7V!%B20S9d!$X2f!#TC&S9e!#UEC!#Vfj!&9h2S9f!}S~0!}SI0!}SW0!}S=!}QG!x}&!$T&$1O2S9g!#QU%1!$Sj,9hQ8n!}a33!$%S$9i!}a&i!}a2i!}aD!}[+!}U9p+048!}A$p+04`O5!}F-Z!}F&jeQ9jQ!}A+N!}A'!%_i4]O2S9kfCQ!}N,ZQ4>f;f0!#tB~!#tBh!#Z}&8~!$4ud!$4r>9i!#tHL!$4h'!wS&!#|/%!#6eB[p+04a!#lh&!#4a3N!#4a+ZQ9k!#4_'!#4L,!#3}D!#3Pf!~p]^!}oBS!~FP8!~;d9gQ!}w/7K!%Kt%!}d-f3!|^&l!}fb:!}a$p+04b!}f/!xz,!t5%meQ9m!}m,P!}m&!yI-!%ou1`O2S9nfG!}t,!sy/f=f0!#t,'2HQ6X!zKJ]p+04c!zK<P!#E<+!sf+9n!zR~!zR|!#O:S60O2S9oO3S9p!#:]Hp!#:]Vp!#:]g!{H2!#:A-!u=$!&s?$Q9q!#:A1q!#:Af<!{T$p+04d!#:A/!{R'reQ9r!{R,R!#:A&1Q1OfV!#:,,!{0$?!#:,~!#:,r9o!#:,~pQ9q!#:,V1!#:,N_p+04e!~`<R!#:,+!&%]%!~Y~!~Y~!~YO5}O2S9sO3S9t!~YIt!~YWt!~Y~<f3!u=&!&~2$Q9u!~Y2u!~Yg>!~T$p+04f!~Y/5!%l_$S9veQ9v!~Y,T!~Y&!&0Z-fY!~`,!s^$fA!~`~!~`us!~`~8pQ9u!~`V!wF&!~`Jap+04g!~`<T!~`+!&5Y1!u%,!#\Z~!#\Z~!#\ZX!#>g2_!#f{$w!#31Hw!#31Vw!%#^7!#\p{_O2S9!'2'$Q9x!#3?1x!$}}-!#3?7!za8!#\pFb!#3U+p+04h!#\p/`!#[J%yeQ9yg04VhS9z!#3_%V!#?:&`p+02cfH!#?<,`Q1hfCf0Q!#\f6_!%7`%5dQ9`Q9aQ9b!uu$!#\Q&_!uc%!#\Q16W!|,,V!#;g+!tK%!#GD~!#GD~!#GDP[O2S9{O3S9|!{^I|!{^W|!{^=!#GDh!u=$}!{P&}!{P2}!{PD!#;iEB!{0$p+04j!#GD/\!{5&~eQ9~Q!{0+X!{0'!&:~4gO2S:0fL!{B-\Q1hfE!#;v~!#;vs{!#;v~pQ9}!#GXV!wS%!#;vIep+04k!#;v/!~o/X!~o,\Q:0!~m~!~mM!%'P&!|Cc9!'FJ$Q!#Xu'!|9'l!|9,S:1!|<]D!|7$p+04l!|<0X!|<%:2eQ:2!|<,Z!|<'!&E+4jO2S:3fP!|<-XQ1hfG!|<~!|<k!%@#+!|1xl!|1WX!|1Ogp+04m!|1<Z!|1,XQ:!$QM$XOS:4!xE&[!xE&!';X5p+05=O7!+Ly$!su&[!$:\+!+M/7!s~+\!s~'!'<}4p+05?!s~2\!s~,!'=V7!s~+]!#`M&!#?E'37p+05A!sw2]!#_5+!sP-!sp/^!sp'yQ1}p+05C!si2^!si,!+PX$g04Z5p+05_!sa%p+05!'n4,!&%r,!$1C~!$1CqZQ8\!#F_o8bQ!%8%tlp!%h@%50p+052!%8%,[c!$Xv,53O3Q!$Xq,g04]G!#6:$3!+<=0:5O2O1S:6eQ:6!$Xl,_O2Q:5!$Xe-!#N2P!$Uv\CQ1!'Pt$S:7!#CoG5!%Q:0O!$RZD!$8P~!$8P~!$8P_!vlJ:7!$8:l:7!&>X&GQ:7O3O3S:8!#H&/!#:Q]!uFK!t?$!$Rf?!~LW!$RN&!|8%!#}c$!$RI-1!%Ri2!sA,4!$R#08J!$RC$!#JH05!#]f$:!$QB$Q:!$QC3Q:9!#@0%:!sA$!sg0!tc%VQ2_!s]42_Q4?Q3!sJ%S:;O2S:<!sh%!uJ%::!uJ+:<Q:9O!$Q{N!#5&Q!$QI$!#5#,p+054!%Ru&!w:$!$Q3,!$9\+2_Q:;O4e!s8+g04^lS:=Q4?g04`RQ:=!$Q4$6Q1p!#:g%_!$hc'1ftp+05`!#:^+Kg04b8S:>!vG&4c!$yS+;Q1<Q!'TY$!u{$S:?!vI$EQ8r!sG,!#us,d!sN'@!sN&2H!#<m,!s~$8<O2S:A!sF,!#>-+!tF-3D!x&$!sK,2!sK6!+G`0!'Y#+O2O2g04bRS:!&FA$:CO2S:DO2Q:>Q:@Q:Dg04boQ:AQ:!$B_$!%gQ=!#4V94Q8AO!$q5E2EQ85Q8D!yY$!%fY/!$i:%NQ:?g04cIS:EQ7~Q1hQ4fO3O2eQ!s7,gO3eO5g04dlQ5j!xE&`!xE+2g04fM!#@f%aQ7~Q2k!uNC!#8NC8Z!#3#B!uV$!~B$!%&w%!}x%!#oz$!|B-!%pA1!{[$O2!u}%!#3_+!$n62|!$n'+!&T#5!#B@g!#:iN8\!#AX_!#5X$2!$`Y34!$`Y$3O2Q:1!#Adjn!#3Y,!z,'6!#J5/a!#FZ'!yC$O4!s>&b!s>+!%^c%uO1O1g04h5Q8NO!,&#&!&%&:@Q7tO1S:!&cN'p+05eQ!%{z$!%{i$dO3S:Gf0!&%&K@!s+4!s%>@!s%-U!%5-':H!s,%IO1!s$KS:!&O4'iQ:!&O4%7x!&%i+1cO1S:K!%|B+:K!%|B%q!&%l+:IO1S:L!&%o+:L!&%j%4hWg04jEg04l3!&ia%4ma!&$P7!vm9!&#i+FQ1>!+yw$:MO4Q:GO3S:N!w%?!&G5-!vrD!w%4!&#s&S:OO1!s$KS:P!vo-P!vJ0h!vl&Q!vR$OO1S:R!sS&:QQ:R!vR'oBg0510g052^!vR&54L!vR$!{d$!&+}%eQ:NO2S:SQ7`!u|/:Mp,2!&i;%g0567S:T!&r7'Q!sU$!v,$!&D/%H!'lZ,!sG-gO3Q7fO3S:U!sE7aO3Q7iO3S:V!sB34FO3Q:MO3S:WO2S:XO2!&7F/eQ:N!tO-!&EB17c!sM'!|U$!sO,p+05\!&6~$:S!s=+!&7'&!s{1O6Q:TQ:UQ:X!tI6!uQ$!&E#0!&Dt'!tD'!&Dt%[!t?,g!t:2g!t5+VQ:W!t56!vA$!&DZ0!&DO'!t5'!&DO%Z!t5,a!t52!&DO4!s>$!w'$1!&:~+:M!&,d1:MO2!sz&4F!sz14FO3O6O4O4!+;P$!xJ3;!y,>IO3Q1K!sB9LO3Q!,67/!s?&3l!y#&!#An&YeQ:Yeg056R!{7%:M!sQ%O4efOQ10Q11O1g058=!sF'f0O3p,4HKRXf1f2Q:MQ2k!t7'!&u-1!s%~!s%]!#7C$!s$~!s$2S:Z!'#h$6b!x}$Z!vH$1p-0f0Q:BQ45Q:Bn0112M000300100!s'&i2U1e!yc$UQ44!&~Y&:Bg059nQ:Bf0O2i2V2H!#I-$Vi2W2H!&-Q$WQ4_!&?k&!xE$!#K?$OO3O1ef0Q:TQ1pf2O1!yV$qQ1]f2!#\f&S:[!s<0!#Gx'1~O4S:\!sC/!#^}7S:]!sJ0!#`I6S:^Q2E!,-X'!zM$_!s8$!,-^+2O3S:!#zd$6!sM-a!,-g12!$u1>S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2S:if5Q:TQ:[Q:hf!#3R$\Q:gf7!s1$]Q:ff8!s1$^Q:ef9!s1$_Q:dfQ!s1$`Q:cfP!s1$aQ:bfOfL!~3%!s$,!v-$!w7%:iO2e!,9u12O3ef3!&964!$VN$!#EQ'!#TsV!#[-%kO2S:jg05:!&ly&2j!&`q,<!t#[1!,A,'!|l$!+yl+O1S:k!&nt$:j!#V@Hj!sS0O!%>n=Q!+|?+kQ2j!,%>&Q:k!u`$Q2H!&Ah$!#5?$f0!#Is&!s\/!,+1&Hg05;4!s^-g05<!+,k$2eQ2DQ2kO1ef4O:i2X2H!#HB$Xi2Y2R9!s2$YO=O@OBi2Z2M!}@%Zi2[1H!s1$[i2\3HAG!s3$\i2]3ROM!s3$]i2^4Wstk!s4$^i2_2W!'`m$_i2`3Wob!s3$`i2a2Ww!s2$ai2b3Sai!s3$bi2c4ZRg!#H@$ci2d3Sao!s3$di2e4ZRg!#pv$ei2f5Sbits!s5$fi2g4ZRg4!s4$gi2h4Q12!vA%hi2i4ZRg3!s4$ii2j4Q11!#MR$ji2k4ZRg!s4%ki2l3Sn!tY%li2m4ZRg!ut%mi2n3Sn!tY%ni2o4ZRg!t-%oi2p5Shold!s5$pi2q3ZR!xO%qi2r5Hlen!tu%ri2s6Hcode!s6%si2t3Hin!s3$!'c~$9!s+$8i2u2HK!s2$ui2v3CST!s3$vi2w3FR!w4%wi2x3ZR!sr%xi2y4ZWB!s4%yODO=!&Pv06@!'7O%O6OBOD!sM$Ni2z3Uw!'d1$zf0O1n2!#7O%00211000!s'$!sF$f!s+$p!s+$d!s+$!&?R$b!s+$lO4Q6aei2{5STRM'!t-${i2|4_H2!%nk$|i2}4_H2!t=%}i2~4_H2!t'%~i304_H1!z=$30i314_H18!s4$1i324_H17!s4$2i334_H16!s4$3i344_H15!s4$4i354_H14!s4$5i364_H13!s4$6i374_H1!tZ$3!'g&$j!s+$hi384_H1!tf$38i394_H1!tf$39i3:3_H!te%:i3;3_H!td%;i3<3_H!tc%<i3=3_H!tb%=i3>3_H!ta%>i3?3_H!t`%?i3@3_H!t_%@i3A3_H!t^%Ai3B3_H!tQ%Bi3C3_!#;=$3Ci3D2_H!s2$DO4Q6Uei3E4F!w&&3Ei3F3H!y6%3F!'=V<!$R\$\!'LT$[!&N|/ei3G4Hws!{7$3Gi3H4TW6!|[$3H!sx>[p+04ZO2S:lp+04!,-Y0e!+9V7!sP7S:meQ!s&&i3I3PR!v?%Ii3J3PR!v?%Ji3K3PR!v?%KO4Q4Y!#?-$6i3L3F6!w#%L!u&$Li3M3F6!sl%!|:$3Mi3N3F6!sr%N!s9$Ni3O3F6!sx%O!s9$Oi3P3F6!w?%P!s9$Pi3Q3F5!xo%Q!s9$Qi3R3F5!xu%R!s9$Ri3S3F5!xn%Si3T3F5!y0%!w^%!s+%Si3U3F5!ty%Ui3V3F5!y<%V!sF$!s+%Ui3W3F5!ty%Wi3X3F5!uA%X!sF$!s+%Wi3Y3F5!ty%Yi3Z3F5!uA%Z!sF$!s+%Yi3[3F4!ty%[i3\3F4!uA%\!sF$!s+%[i3]3F4!u4%]i3^3F4!u4%^!sF$!s+%]i3_3F4!u4%_i3`3F4!u4%`!sF$!s+%_i3a3F4!u4%ai3b3F4!u4%b!sF$!s+%ai3c3F4!u4%ci3d3F4!u4%d!sF$!s+%ci3e3F3!u4%ei3f3F3!u4%f!sF$!s+%ei3g3F!~0%3g!s9$gi3h3F3!tl%hi3i3F3!uT%i!sF$!s+%hi3j3F3!uG%j!s9$ji3k3F3!u#%k!s9$ki3l3F3!uG%l!s9$li3m3F3!u#%m!s9$mi3n3F3!uG%n!s9$ni3o3F2!u#%o!s9$oi3p3F2!uG%p!s9$pi3q3F2!u4%q!s9$qi3r3F2!u#%r!s9$ri3s3F2!uG%s!s9$si3t3F2!u4%t!s9$ti3u3F2!u4%u!s9$ui3v3F!#7#$3v!s9$vO4Q4QeQ4Q!|O%!#7C$!#OH$!&u@$!'v;$!'v3$!#6#$!u$$!uA%2:!s+$;!s+$<i3w5wnext!t/$wi3x5whav!t$$3xi3y2nx!s2$yi3z5s!sA+zi3{5ndis!s_%{i3|4nlen!s4$|i3}5ncod!sR%}i3~2db!s2$~i402l!s2$40i412dc!s2$1i422l!s2%2i435extra!s5$3i446offs!'Jw$44i456length!s6$5i463!'K<%46i473ou!s3%7i484!#?K$0148i494!#=~$0149i4:4c!sP':i4;3ci!u5$4;i4<5flag!s^%<i4=4la!u`%4=i4>4m!uQ&4>!+o>Ri4?6t_modei4@6t_lasti4A7t_!t?$i4B5t_cini4C6t_couti4D6t_holdi4E6t_bitsi4F5t_!sC$G5t_reti4H8t_!v4%i4I8t_!vP%i4J7t_!vk$i4K4t_lci4L4t_dci4M4t_lbi4N4t_dbi4O7t_!w}$i4P6t_nleni4Q7t_!xW$i4R7t_!xq$i4S4t_nxi4T7t_!yG$i4U7t_!ya$n011210101G114?14@14A14B14C14D14E14F14G14H14I14J14K14L14M14N14O14P14Q14R14S14T14Up!&nT&7p!'Y`'p+01np+01mp+01bp+01a!'5}'_p+01^O;i4V3CXl!wq$VpB013Y!|Q$Y!s2$[!s+$!#6G/!s8$]!s+$!#69/!s8$_!s+$!#6'/!s8$!ze$!#5u0!s8$!{4$!#5g0!s8$!{|%!#5Y/!s8$i!s+$!#5X%!s+$!s8%j!s+$h!s8$!s+%!s8%!uN$!#5<&!s+$!s8%!};%!#5-%!s+$!s8%p!s+$!#4x%!s+$!s8%r!s+$!#4j%!s+$!s8%!~9%!#4\%!s+$!s8%v!s+$!#4N%!s+$vi4W3F!#DG$4WpB214Wi4X3F!#DL$4X!s9$Xi4Y3F!#DQ$4!wO$4Yi4Z3F!#DV$4Z!s9$Zi4[3F!#D[$4[!s9$[i4\3F!#D`$4!wp$4\i4]3F!#De$4]!s9$]i4^3F!#Dj$4!w~$4^i4_3F!#Do$4_!s9$_i4`3F!#Dt$4!x4$4`i4a3F!#Dm$4a!s9$ai4b3F!#Dr$4!xB$4bi4c2F!u3%c!s8$ci4d2F!u2%!xN$4di4e2F!u1%e!s8$ei4f2F!u0%!xZ$4fi4g2F!u/%!xT$4gi4h2F!u-%!xN$4hi4i2F!u,%i!s8$ii4j2F!u+%j!s8$ji4k2F!u'%!xl$4ki4l2F!u&%l!s8$li4m1F!s7$!xw$4mO4Q43ei4n3SEP!s?$ni4o2AL!s2$o!s+$VO4i4p3CX!u]%!#Og$!#9\;O4i4q3SI'!sS$q!s;$!'[H$u!s+$!yD$2w!s+$!{~$2`!s+$!|J$2^!s+$]O!#O`$!$4A$8i4r4HP00!sx$ri4s4STD!s4%si4t3HP!u[%!t5%s!s+$!zq$!#;$&i4u3STD!sK$!tT%;i4v3Ls!wO%vi4w3Ls!sk%wi4x3Ls!vy%xi4y3Hu!t|$4!&g:$Ni4z3Lt!|9$4zi4{3Lg!s3%{i4|3Ls!s3%|!sS$<i4}2cf!s8$}i4~2l!s2%~!sD$Li502r!v/$50i512!#9J$!#C~$2Ki521!}x$52i532Rb!s2$3o").
Qed.

End Leave.
End FXG.
End S_LeaveA.

Module S_Leave.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry.S_Loop S_Ret OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry S_Uw S_LeaveA.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.


Section Leave.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).
Hypothesis CX : ctx_ok ROMHI_S cx.
Hypothesis Hh : m_halted MD = None.
Hypothesis Hfin : forall i, 0 <= i < c_n cx -> 0 <= fin i < 256.
Hypothesis OBLOW : c_ob cx + c_osz cx <= c_u cx - FRA.   (* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_spec_s.
Hypothesis ADLER : adler32_spec_s.

Hypothesis HKRL : KRL cx fin MD T M0.
Hypothesis HKRX : KRX cx fin MD T M0.
Hypothesis HKW : KW cx fin MD T M0.

Local Ltac open_leave CX SI st HP0 :=
  pose proof SI as SI'; dand SI' as (RNG_ & WIN_ & PROG_ & MODE_);
  match goal with H : MODE _ _ _ _ |- _ => pose proof (reach_bounds _ (proj1 H)) as Hmb end;
  pose proof CX as CXc; open_cx CXc;
  repeat match goal with H : 0 <= c_K _ _ |- _ => clear H | H : c_K _ _ < _ |- _ => clear H end;
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext];
  icx_cbn;
  match goal with H : RNG _ _ _ _ |- _ => unfold RNG in H; icx_cbn; cbv [N_CODES N_LENS] in H; destr_conj H end;
  match goal with H : PROG _ _ |- _ => unfold PROG, Wm in H; icx_cbn; dand H as (PR1 & PR2 & PR3) end;
  zkeysb; unfold L_LCHECK, L_LDT, L_UW_ARGS, L_LNOWIN, L_LRC, L_LEAVE, L_UW, L_UW_RET, L_UW_CALL, L_RET, L_MEM, T_ZW, L_ZB in *;
  cbv [A_ZCALLOC A_ZCFREE A_ADLER32] in *; pose proof two64_eq as TW64;
  pose proof (proj1 (wsz_facts cx)) as Hws0; cbv [WIN_SIZE] in Hws0;
  unfold fp_call, fp_loop in HP0; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE] in HP0; cbn [app] in HP0.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma leave_dt_s : forall Rb l M st rv lf cf,
  sinv cx st lf cf ->
  zget_l Rb l kSP = c_u cx + -240 -> zget_l Rb l kGP = c_K cx kGP -> zget_l Rb l kTP = c_K cx kTP ->
  zget_l Rb l kA0 = c_u cx -> zget_l Rb l kS0 = c_p cx -> zget_l Rb l kS1 = t_bits st -> zget_l Rb l kS2 = rv ->
  zget_l Rb l kS3 = c_osz cx - t_cout st -> zget_l Rb l kS4 = c_ob cx + t_cout st -> zget_l Rb l kS6 = 16209 ->
  zget_l Rb l kS7 = t_out st -> zget_l Rb l kS8 = t_hold st -> zget_l Rb l kS9 = c_n cx - t_cin st ->
  zget_l Rb l kS11 = c_q cx + t_cin st ->
  hideP (c_w cx = 0 -> c_cout0 cx < t_cout st /\ t_mode st <= DONE) ->
  s_std cx fin M -> st_at R_segs cx st M -> strm_at R_segs cx st M ->
  mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
  mpostL R_segs M0 M (fp_call cx) ->
  realizes R_segs (zcfg R_segs L_LDT (zupd Rb l) M MD) T.
Proof.
  (* UNPATCHED: the updatewindow call of the leave tail (0x16e00, before the totals): the
     arguments, the call, then the zcalloc continuation KW or the return to L_UW_RET (leave_uwret_s). *)
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#:}xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4p'5g0000S10g000]S11O1g001;S12g001[S13g002;S14Q11O2S15!sH$2`S16g004=S17Q11!s%%pB1000!s2/g005]S18p,2cxf3f1f0O4g007<S19Q11g007VS1:f7f6g0097S1;O3g00:US1<g00;2S1=!sd$!tF$<PS1>g00<nS1?Q!s%'g00=SS1@Q!s%$g00>8S1AO1O1S1BO1S1CO1S1D!s7%E!s,%FO2S1GO3Q!tV$Q1:f8f7g00>]S1H!tQ$@;S1I!tI$Q1HO2S1J!sT/9f8g00AYS1KO3Q!sO+KO2S1L!sO/:f9g00C7S1MO3Q!uC+!sI/;f:g00GIS1N!tH$HgS1O!sN6<f;g02<GS1PO3g05>US1Qf9!sK1=f<g00EkS1RO3f9!sA/>f=g02=eS1SO3g02M@S1Tg00g[S1U!w'+1JSS1Vf;O1O2!sd/?f>g02?CS1WO3Q!wd$f<S1X!s_&Q1Vf<!sZ3@f?g00JES1Y!uP$EMS1Z!wm$!x++@!s+1@Q!wt%[!wm%\O1!s$'S1]!s/'^!t2/Af@g00KcS1_!t2$MAS1`f>!v41BfAg02B?S1a!vY$@6S1bf?!sK1CfBg02C]S1cO3Q1Tg012DS1d!v9+3c7S1ef@!u]3DfCg02FZS1f!v9&10fS1g!v9+efA!sZ%g05AWS1hQ!{e'i;S1i!{G,DoS1jO3S1kg01E7S1lg01TJS1mg028iS1n!w5-CO1O2g01MgS1og01A[S1pfCO1g05CES1qO2O2!}?%!t'$NaS1r!sf$p,3finfD!vO$PGS1sg00QfS1t!}`%DfE!}^$SRS1uQ!s<'EfF!s<$U3S1vQ1Z!wz$!|v&wQ1tfGQ1<Q!zy+!sH'!xV5!sZ&xO1S1yO1S1z!xH'{O1S1|O2S1}g00VTfDO6Q!t;,!sb,~O1S20Q1tfH!tCGz!y^,!sf$21O2S22g00X5fDO6g00YWS23!ub%M0fIg00[9S24!}>'4g00\iS25g00^MS26g00_oS27g00aQS28fJO1O1Q26Q!s:$c7S29Q1tfJ!tn$!~V'Q1>!tn-!s%2!uK$:O1S2;O1S2<O1S2=O1S2>O1S2?!u0%@O1S2AO2S2B!uc1!|U2!ss$CO1S2DO1S2E!uv1FO4!t{'Q!tv+O!zG,dWS2G!sJ7!~N,!#39&!sL7!{9-jYS2H!sQ4g00l7S2!#66$fJO2!s?-m_S2J!z4+JO3!sB-o>S2K!s[07!y6'AO1!tL&!}/,!}r'!{W%O6!}<$!s$0g013bS2LQ1tg015DS2Mp,2fx!s6$5E5S2Ng018LS2OfLfKO2fJp,2MDO6p,1TO3f5Q!xj%!us&KQ2BQ2FO4!s6&L!zZ-2G!s=+M!vh9!sD&N!v`,Q!v[-Q!vN'OO2Q!vA-PO3Q!v4'QO2!v/2R!v/?fNQ!#=5&RfPfOO4Q25!w4'19kS2P!sD%SfQfPO4S2Q!wT,1;IS2R!sF&!x1/1<gS2S!s?07g01>FS2T!su0!wV'Q!wG$Q!wB,Q2NQ2OfVfUO2fT!w810Q2QQ!tF'TO2Q!t9'UO2Q!t/'VfTfSO4g01?eQ1pfWO1g01C<S2Ug01CW!s:&O1Q1l!#74&1ERS2VfW!}]&A!#8m$lg00DUS2W!#8?&pfX!ss$G4!#8S+!s:'HdO3O2!s<'VfXO1Q1jO3!#7/&!t<+!tb,L!sm$lQ1oQ20g01NCS2XfXO1O2!s='!s5$Q1ZQ!~&%Y!s@'g01OeS2Z!sE$!s=,!xl$@Q2>O1!t0$QGS2[!sx%S2\!s{'[!s{'!#3:+!s%$!#40$]O1S2^!#39'2S2_!t'-A!s~$RhS2`!s~'a!s~'`!s~+D!s@%b!ue$!sb%jf0O2S2cQ1mf0Q2ZfY!xq%S2dQ1ofXg01Tf!wS%VSf1!~Z$1ZQ1BO1S2e!vd'i201jpB1120!~+1!w'<XF!w'%!uu%!uB%!u%%2b!u/'!ve%1<!v9'!uR'!vu&1Q!tr&f1!tc&CO1S2f!tc,11i!tc$1g01Z:fXfU!tl:g01[`!z@+g01]F!zt%XfUO3!u;<^l!y@'g01`^S2g!tv%fO2S2h!we4b@S2i!we'j!uY$i!xb/!s%-2@!#8k-kO1S2l!vpBcc!vp&jQ1m!t$1!sg%mO1S2nO2S2o!sm>eS!sm&h!ss'lQ2oQ1mg01gFS2!|g$Q2n!xPDhi!t^,!si&Q!sd&!uf5!s%B@!#?N&2qO1S2rO1S2sO1S2tO1S2u!#<9-!s$-!tn/!#34-!tn%jZ!#34-!s:%lKO3O2Q2o!#C+%!yD0O2f0!#3S$!xF+!tl+!}h+?Q!#GJ-!s$%S2v!yr'2!s`$!s2$!~H-!#Go&2w!u$$,2CXg01n;g01o\S2x!#8r$2!#8X,21DQ!s>+S2y!#89+22fS2z!#9L%!#87%24G!sT/{!|S&!#829\f[O2fZ!#823yQ!s~+Q2{!t[+!uH$<g025iS2|!#:w'Z!{&$S2}O2!#M|,2S2~!tz'!s_%!#Bi-!#At3!x]$30O1S31O1S32O1S33!vJ$34O2S35!ybU!s%R2m!t=%6!xD437!s3/8O1S39!sK3!s$1S3:O1S3;O2S3<!u},mQ1j!#?|+O2S3=!vB3!#Gu>!s%2BO1S3>O1S3?O1S3@O1S3A!tV3BO2S3CQ!wv+O2S3D!tC0!#@>&g!sH-E!sH0j!#@L+O2S3F!uG0d!u#-!vG$2S3G!uL3!#A=4O2S3H!te1I!vG3X!sC-J!u&8U!sH-K!sH0U!te/6O1S3LO2S3M!th3!#D:52S3N!{003O!v,3i!sC-P!sy3!#Do+lO2S3Q!u\1R!sr1g027HS3S!sH-T!sH/!s@+!vY1U!t`3n!sC-V!sC0n!uX8W!w3/2n!|lL@Q2;O1S3X!yw'YO!{f8ZO2S3[!u@0Z!x@1\!sC2!vD0]!sC,!#7_$!#[-&;!#3l/3S3^!sP1g02:K!sU'g02:iO2S3_!#Od&!|-%2Q3_O3S3`!sb&!vg-3_O2S3aO!#LN$mQ3_!#4#Y3:!v77!s$3S3bO2S3c!tc$!tY21JO2S3d!tY+1JQ!sT%e!sT8!{F$f!sT,L!sT&g!sT8!vn'NO2S3hO2S3i!uj,h!sa&j!sa@PO2S3kO2S3l!sa,k!sa&m!sa@RO2S3nO2S3o!sa,n!sa&p!sa@SO2S3qO2S3r!sa,q!sa&s!sa@WO2S3tO2S3u!sa,t!sa&v!sa>g02@aS3wO2S3xO2S3y!sf,x!sf&z!tI@YO2S3{O2S3|!sa,{!sa&}!sa@!zO$~O2S40!sa,~!sa%41!sa@aO2S42O2S43!sa+42!sa&4!sa@cO2S45O2S46!sa,5!sa&7!vJAE;S48O2S49O2S4:!sf,9!sf&;!sf+!tF4fO2S4<O2S4=!s^,<!s^&>O!#VD3!s$_!#AN:_f^O2f]!#AN/S4?f2g02H9S4@g02HUS4AQ2~Q4@Q4AQ3<!s/'=!s/'D!s/'E!s/'F!s/'G!s/'I!s/'J!s/'K!s/'M!s/'O!s/'P!s/'R!s/'T!s/'U!s/'V!s/'W!s/'[!s/'\!s/']!s/'^!s/'`!s/&!s5&aQ3c!s81dQ3e!s81fQ3g!s81iQ3j!s81lQ3m!s81oQ3p!s81rQ3s!s81uQ3v!s81yQ3z!s81|Q3}!s8040Q41!s813Q44!s816Q47!s81:Q4;!s2'=Q4>Q17!#Z4'0p+02Ep+02DO4!#hA'p+02Kp+02JQ1PO3Q1Qf1!#iC/p+02L!sL$Q1SO3Q1T!#?s-Vf2O!#i:0p+02M!s[$Q!#lN%!#?{-Vf3!sV6N!s[$Q1_O3Q1`f4!tO4O!sL$Q1aO3Q1bf5!sG4P!sL$Q!#k6%!#CL-ef6!t@6Q!s[$Q!#k,%!#CW-ef7!sV'hQ1kQ1lQ1m!#?\-Vf9O!#L~+9O1Q!#j>0Q1s!#_6'9!t:$O4Q!#is,!tN$RO4Q!#^O&;!u7,O4!#\}'<O!#\}+=O!#\}+>p+02S!sj'!#Vo%vQ1pf?!te-?O1Q!#NS$!~s:p+02Zp+02YO2p+02X!~|0i223HmbpB1122i235MODE_!s5$3i245PROG!s5%4i254WIN!s4%5i264RN!sB&6i274STRM!s4$7i283SAT!s3$8i293WHY!s3$9i2:4Ls11!s4$:i2;3Ls9!s3$;i2<3Ls8!s3$<i2=3Ls7!s3$=i2>3Ls4!s3$>i2?3Ls3!s3$?i2@3Ls!st%@i2A2SI!s2$Ap+02F!xs$!s%Bg02I1S4BQ4B!sO@8!#8q&JfS4CfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OGp+032p+031!}G138p+037!}G'Q4CfG!t&OOG!|-339!s}$!}x8Q4CfH!t/O!t,$!|_23!t4%!~Q8Q4CfI!t1O!t/8;!t4$!#3&&Q4CfJ!s|O!v26<!s}$!#3[&Q4CfK!szO!sx6=!s}$!#447Q4CfL!t/O!u{8>!t4$!#4e7Q4CfM!t1O!t/,!#5>9Q4CfOfN!s|MOGS4D!#43+Q4D!#5s>Q4D!uI$!#5t/Q4CfP!tDO!|T%?!#6M+Q4CfQ!sjO!sh%!x%%!#6~+Q4CfR!soOOG!#7W+Q4CfS!seO!sc%T!sc+T!seO!u7%@!u~'!#8a,Q4CfU!ssOOGO1S4E!x0%4E!#99'!#^p-j!#qX-Q1ofS!#Ty-O!#Tv/fR!sQ1R!#Tc-O!#U+6!sX2Q1jfP!sj1P!#Qw,yO1S4FO1S4!u/$H!sb4Q!s8/mfQg02LFS4IQ1w!s~$!t$1g02LcS4JQ1Z!#n{$4K!uc$!s|1!#6=,fRO2S4LfO!so1O!u]<TfOQ4LO2!u]-!sB+>Q38O1S4MfU!#z/'mfUQ1Z!s?&NO2!#K/,!#g?&fTQ1j!#3-&fT!#sw+!t05jfN!t$-NQ3b!sx-!sL-M!sL-M!tN$9O1S4O!sT9L!sT-LQ!sL;K!sL-K!sL<H!sL-H!sL<G!sL-G!sL<F!sL-F!sL<E!sL-E!sL<D!sL-D!sL<CO2S4P!sO+C!sO1!sL'BO2S4Q!yF/B!#kZ3!#kc-xO1S4RO1S4SO1S4T!#Yf/4!yB&!sq$4Bp-0fJQ1lQ2cQ1of0Q!sF$2S4VQ4AQ4Ai2B1xi2C1on0112B00031012C0!#7E$!sn/IQ!s\'!sR?!uJ%AO!{N1jf@!s8/1!ta'mf0!#\n/!}n%WO1S4XO1S4YO1S4Z!u%%[!#nn&jp+03Df!#Ur$1m!s4+!#r'%!#9R$pB112!#mN$!t>2!uy'\!sv0C!sv0!s4$!wu%!sv2O2!s$a!#HN<3Gp+03FO2p+03E!#TL1]f!#OS&!vm%TO2!s6+fV!#6p-!sM0W!sM/Y!#45-!sM-!#6j'[!sd2!s6/f]Q4H!sF2`!s6,mfbQ!#6E$a!u\$!s]+cQ4JQ4Kff!s=0!#640gO2fd!s[/f!tx:Tfh!s`1kO2O2fk!sK+!sQ+4Mfq!x<$frQ4N!sF+!#5{'s!#5{-s!#5{-!sp31jfp!sp%!#_l$!sF6s!sF%t!yG$!sF6v!sF%w!sF;y!sF%z!sF;z!sF%{!sF;}!sF%~!sF:p+01A!{A'1B!sL>D!sL+E!sL>G!sL+H!sL>J!sL+K!sL/!sF+L!s9-p+01N!}O$!sr'Bp-0p+01X!#3{>!sS3Y!sSF!tN+S!ta5!|c-1Q!#3v04Y!~~%S4^!uL%!s7%!#3y5!sb$\Q1lQ!sQ2!#3T4!#yq1!s%&!|>$!#JN/p+01!{P$p+01hO2!{j0p+01jO2S4_O2S4`Q1T!s8$!#pA-O2g02M]S4a!s9+S4b!#75'2WQ1mQ4`Q!sF-Q!#qR-!tN+!#6M$!|S'p+01g!#PM1!#q^,4!$'N%!sR-4_O3Q1mg02O<S4dp+01!$&^&1!#5s@4^p+04]!uy$4\!#5s1e!z-$Q4b!uA&!vf?l!vf'i!vf6!u[$!u}@!se$!ux0iQ!u_4i!t#4l!#Mp$mQ!uk$!$2{&g02Pm!#O7%3!#6>%Q1ZQ2=O1S4f!sZ$2U!zE+!$<`,2S4gQ1o!s8,g02RPS4hO2O2S4i!sZ$k!t%&!sK+Q1j!$1{&S4jg02T3Q1kO1S4!sQ54h!sQ,lO2S4mg02TLS4!xP+3Q4ig02V>!$Er&g02WgS4oQ13!#X_$O2S4pg02XGS4q!s9%!v8$!$%_'2}O2S4rQ2}O4S4sQ4oQ4pQ!sR,!$&0-3AO1S4tO4S4u!sO4!$#='3BO4S4v!sG4!$@b6S4w!sN4!$@l6g02XgS4xQ4pO1S4yO3!s$%S4zO3S4{p-!$VZ%!s%34og02YGS4|g02Z3S4}g02Z_S4~!#\B$[HS50!s1%\1S51Q!s%:g02\PS52O1O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O2S5;Q!t6$Q!t1$Q53O2S5<!s4'2O2S5=O3S5>O3g02\oS5?O2S5@!v1$|Q!s/+4}!sn16O2S5A!s:14O2S5BQ5>O3S5CO3Q5?O2!sf4B!s[1!tT$1O2Q!tV%DO3S5E!s`$S5F!tK:1Q5:!#>R$!s</9O2Q5CO3!tG+xQ4|O1!wn'O3Q12!s8$g02][S5G!s\$!s+,g02^9S5HQ11f7O2f4g02^WS5IQ11O1O4f2Q!sC%!ur$JO4f!se+!s=$5O2S5Kf3Q!sX+!yK$_5S5L!s7$g02_SS5Mg02`7S5N!s;'`bS5Og02aAS5PQ5Pg02aaS5Qg02bAS5RQ!sQ&Q5OQ!sG$Q!sB%eS5S!sB7f9O6S5Tg02cIS5U!se:cmS5V!um%dXS5WQ11Q2qO2S5Xg02e;S5Yg02ebS5Z!sA$lO2S5[!uI$fES5\O7O7g02feS5]Q5PO1Q5M!t97Q!tP9Q!tK$Q!t'%3ZO2S5^Q5YQ!tW&!zz$_O4Q5\O7Q!t0^g02gGS5`!t;$!t&$1xO2S5aQ5[O3!t@$!t5g!u?&1jO2S5b!s}$a!s}&S5c!t$abg02gjS5d!u7'!$>>%2S5e!u1h!v;/?!t&+f!wc'BO2S5gO3S5h!vNnbQ5dQ5f!u7tAO2S5i!u2'4O2S5jO3S5k!u2$!s<%;O2S5l!wf+m!tLg_!t'&2}O2S5n!yr&i!uVne!uY'~O2S5oO3S5pQ!}\$hQS5q!sJ$iQ5nO3S5r!tF4R!wjYYQ!sr-R!u2\r!tf&s!wL-bO2S5t!t'`b!w'0S5u!tr_!yK'4tO2O3S5v!t'$!tog!{L'S5w!smYh!tYl!#38&S5x!smYp!tYIc!wP_aQ5X!|O&!t7'g02i4!s`7O5S5yO7!s$68!s$5g02iX!sl,QO2S5zg02j:f0f2g02jlS5{g02kFS5|g02kfS5}O2Q19Q!s6$lFf0f2O2Q5}O3dg02m2!}I$jf1O3O4S5~i2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1pB012Gi2H4__x2!s4$Hi2I4__x3!s4$Ii2J4__x4!s4$Ji2K4__x5!s4$Ki2L4__x6!s4$Li2M4__x7!s4$Mi2N4__p!t0%N!#E};1lf7Q1of5Q!$Sb$Q1oQ3Zf7!s0%1<f6!#>B$60f8!s:&jf7O2S61Q1mQ1jf6O2S6!sT,3BO2S63f;O2!sG&!sr,7Q34O2Q3;!s8+>Q2}O2!t%+<f;f<O2Q1Tf9!s@$O!$Pw'jQ1Tf:!#6f$64!s>,<Q64!s<$!#Z?$!sT'f:!sI-f:!~<$!sH2;!sH/;!u/$!sH2<!sH/<f=!sG4>!sG/>f?!sG'4AO!#a55!#UU'!s+Y12G!s+$H!s+$!$$U$J!s+$K!s+$L!s+$!$&?$Nf0Q4g!$Df+!#On-i!#L}3!#M9-!$M{+!#N?&f1p+03Kp+03Yp+03[p+03cp+03mp+03op+041p+043p,5OBLOWOBi2O7__arith!{W$OO4g02mQS65Q16Q!$o:,0Q4{O4S66i2P1M!zl$PQ4{!#UC$A!$gw,p+04bO3!$UV-o7S67Q1tp+04c!$SM33@O1S68O2S69!$Ph,4S6:!#XM'!se>4WO1S6;O2S6<Q1j!$mg,!s[/!vM5!$me-32<S6=!t10!$Q{-2;O1S6>O2S6?Q1Z!#lM$6@!t9:!sc/!uM%A!tf2!t8=!#k$$2]O1S6BO1S6CO1S6DO2S6EQ2f!skO1?Q2!sd$FO1O1S6GO1S6HO2S6IQ!$pb5!u9<!sw+4S!#n~%6JO2S6K!$PQ,!sl$!tbI!$gS-!s%%30O1S6L!$Ju2O1S6MO2S6NQ!$S2%!$l`+!s$,!#\|4!$LYA!tA$!#qG0O1S6OO1S6P!s6,Q!#]i%ep+04d!{L%c!#]i06Rf0Q6:!vW,dQ!z@&!s9,e!z89!vH,fQ6?Q6@!sZ/gQ!yG&!sL,hQ!xm&!s9,iQ!x61!sf,jQ!wb1!sZ,kQ!vk/g05Fc!vU+6Qp+04np+04mp+04l!uc$p,1Tg035^S6Sg036AS6TQ2<O1S6U!sp$@Q!$b0/@!xW4!wB4!sV9@!s|$!s$US6VQ4@g036_S6WQ6UQ6VO2dO3g05HEQ6SQ6T!}f&X!~%$rO1S6YQ4@Q6WQ6XQ6Y!sU$!sP$X!uI&4RO1S6ZO1S6[!sP-[!sP/2!sj-2Y!tA'I1g05J_g05LMp,2Hhg03=>S6\!#bT$!#u>$!zq5<Q6QQ20O2S6]!z7&oQ4oQ15Q4qQ14Q11Q30g03OCS6^Q6UQ1Tf0!$3#$4o!x#$Q4FO3!{z$4!s6$O3!zs%m!$={1Q1zpB012QQ!tc$!#d422:O2S6_!tu8!tj?Q!te'p+028f0!tXD!tS%g03M\S6`!}t6@Q!}F/a!u[%!t727Q6_O2S6bO2S6cQ6b!z}9OjQ11Q!sG$g03PFQ6b!#B8+!#][85O2S6d!s:'<Q5DO3S6e!#]T%S6f!#]W+S6g!#]R&!#\`/2O2S6hf!s5'3O2S6iO4S6jQ!#\a%!#P}X!#PY'!s/%fQ5eO3S6kO3S6l!#Jd06!#SB`6k!#O#06n!#S/`e!#N,06o!suaf!#Qd,LO2!s}+p!#S]`!#Pt$MO2Q5YQ6!#W-&!vHBlQ5d!sa'N!tZ+!#LU+Q5zQ5~!#K<$!#K0$!#K#$!#Jw$!#Jo$!#Jg$Q!#Ij+o!~E&Tf!yd&qO2S6r!s2%s!sF&2!yp%tf!#oq$f4f3!s/&!v4$S6u!#Fy%4MQ1Tf4Q1Tf5f6O!sk$!#{<$Q6v!u+%2!#FUL!$Pj$;!#3C08f~p+01Cp+01Qp+03jO7!#E-%2O4Q!~F-!~//b!}o9!v#,!|y&!|t+!|P/!w\Ag05:MS6w!x6/!wOV9!st$rQ6rO3!v%KO3!up%g03e7!un4!#6?5b!#6-$mO3S6x!v%26SQ!#<_2!$3>1!#<D&4Y!#;q<y!#:Q&UQ6y!#:Q%3fZ!#;B+!#;?$z!#;:,z!#;d14FO1S6{!sH-{!sH,T!#<M%|Q1j!sH'|Q1j!#;d&N;g05Oig05QWp,2Hh!#9z&!$J[,!#9z'}Q!#;q:aQ20O2!#:&:2rQ1<f0!tE$O4!w/6!#:B%!#;@3;!#:R/S6~!#:W>!u0&!tt;!#Fo06OO1S70!wO+71!u3=f0O4Q!tJAg04ma!t:+71!yh82rQ6}O4Q6xO3!ycB!#CJ=!s%D@Q6G!uL'2!z8;!s$5S73!zJ,73!#Ba2AO1!yx,!#F/&!y}-1zO1S74Q1ZQ72O1S75!sU&74Q75!z,'SEg05U3g05Va!z,$p+01^!$KU/Cp+02>p+02=p+02<!xv$!zA$p+029!y?$p+027p+026p+025p+024p+023p+022p+02!yU$0p+0!$/L$np+0!$/|$lp+01kp+0!$-:$ip+01hOG!wV$!$I,$!#Hj'm!#MI04KO2S76!$IG$p+02?!tx~!tx6OGS77!#JD%XOS78!vR+77!#4T$4!{]?!#4T7!s%'6Z!y/?9!|&%50!{831!#oc$!t40!|c/:O4S7;!~m8!#3e0<!~w@9!~w4<!~w,o!#zL%!}R$np!%,L1!x;+oQ!x%/Ap+02@p!x3~!x30OGO1O4Q!wy-!tU%Bp!tZ~!tZ5!{M$50!%CZ,!v>+51!#Xt1YO2S7!tP$B!#X15!sU31ZQ3?O1S7=O2S7!u9$A!s]I1?Q2EO1S7!se$@O2S7A!u,$!seF6;O2S7B!uW$!t<L1?Q!#X$&S7CO2S7D!w%$!sgF4tO2S7E!wS$!t>O1@Q3>O1S7F!tF'GO2S7H!x?$!#[65!so7!vB$IO2S7Jg05Z0S7!%IW$!x~$O2!slI2!tT$LO2S7MQ!sg-6!sg1!uF@6CO1S7NO1S7OO2S7P!zF$!v,O!%Du$S7QO1S7RO2S7S!{,$!tQMGO1S7TO1S7UO2S7V!{g$!wXR!#_k$!tX%WO2S7X!|P$!slL!zo%YO1S7ZO2S7[!}2$!tSR2D!tS,\O2S7]!}s$!#`L'!x9=4XO1S7^O2S7_Q1<Q22Q4JQ!~V&!#5t$O!$MLA!#8|4!#88'3!#72%!#7cG?!#7c?<!#7c3?!#7c'52!#7c,51!#`[07`f!$Dl&!vi+2Q!#4B$CO4!sA34Q!#3~$D!sA56Q7A!y9&!sA38Q7B!z;&!sA3:Q!~x%!t:6<Q7E!t::>Q!~6%E!sA,!x3'@Q7J!}+/F!vV%!sK1BQ!}Q1G!sK/!t3'DQ!},%H!sA5FQ!|\%I!sA5HQ!|8%J!sA5JQ!{e%K!sA5LQ!{A%L!sA5NQ!zn%M!#cr,5OQ!zO42M!x`%g05[Rp+05P!$>X6p!xN$!#Pj5!#ZK$1O2S7a!#ZF`!$/i$!#Y3'7b!#W=+uO8S7c!#QA@Q1!#w`&0!#vt%j!te%d!#TA-f0!|,04RO2!#Q,$!uR7!uHc!$5[$!#H]&S7e!$/k9u!#X>BQ!#X+%!sq%!uW$!uM5!wq-4P!uM/!#`F16e!#_z$7!#_z-7g!#V+7!$1U_j!$%'%!$3a'7h!$2WfiQ5fO3S7i!t'$q!t<'nO3!t6+j!t6,!sw?!si&!$&s&!#\f^<f2!$6]$7k!#~F-1f2!#~5$3!#~5%S7!#|E&!#\v$7mQ3b!#\63!#Y#3!#wi-!#z|4p+04`!#zC'5!#\0%7g05]ES7n!tu%!t'%!s21l!%b\0p+05Q!~\7f0O6!s`$!#~_&1f0!$Oq$m!s1%Q1ZQ2?O1S7oO!#^U$121S7pO2i2R1f!vP$RO2Q!t[RR!t[<7pO!$,,$R!#;o=T!#;oN`!#;o?]!#;o3`!#;o+S!#;o-R!#LT2!u[CT!u[@!sY8U!sY81!wk22!wk,!s1$Q!wc/!vU>X!vUOd!vU@a!vU4d!vU,W!vU/V!vU4!uk3W!uk83!uk25!uk,5!uk4p+02H!$z],p+02kp+02jp+02ip+02hp+02gp+02fp+02e!u&$p+02cp+02b!uK$!xm$p+02_p+02^p+02]p+02\p+02[p!%2U'p+02Xp+02Wp+02Vp+02UOGO2g05]_!w>$p,6MEMCPYp+05\!w>OhO2S7q!wA>e!wA4!sY$rO2S7s!wG%[!$Tb%7!v~$Z!#gp,!#3t+!#FU+!wC5!#{|+!u[1hQ7sQ1Gg016cS7u!sk,p!vu&5XQ7rQ7q!$1?+f6!#cg/!tN,!#gt%!#5Y-!#b2'5{!sS0O2!#x0$5\!uS$Q4RO3p+05QO6!sQ&7qO2S7v!s4'sO2!t?'G!t80G!t1'S7w!t4'GO2S7x!t011!$KB%!t5$T!t5,uO2S7yQ7yp-0!$9Y+!#Aq3!#uS$!$R~$f2Q!$T23!s+&6hf2!$SM+S7zf!s\+!$T6$!s27O4S7{!#=_C!#rN9!#=3V!$Q`$CO2S7|Q6wQ5b!#<}'}!#sg`!t$$3XO2!s}2~Q!$UH94O6O7S80O8!sH;5O6S81O7S82!$J2fZ!xd$:O2S83!#uVG83Q5d!#?`,7!#?`MNi2S4__p!#;F$S!yy01l!{',jO3S84!s9,2!s9&5f!%u7'f3O2S86!#6<'!u:$Q1mQ7:!%%/$2S87!#?|9N!s+$Sf0Q4!%50$op+02YQ2l!#:S%mp+02X!s6&m!sC/!$g:%!#5w$Z!$e&&O!#vN'S88!sK,W!u,&9!su%!#3y'f1!#@x&Q87e!u9-u!u9&u!u9&e!~B'O!#3[6O!#3[1S8:!~P'!sA+2S8;!~W12C!~R%PO6Q!$-''f!t#-p+02g!#4W0!sI$!#4R21y!so$2T!so-5X!so15Y!so45X!so32D!t`%N!so'Q7r!u_0!#8[1iO2!#6F17r!#6?3F!tk%S!sz,q!sz0!#:21!sz/7v!u_2z!sr%RO6p+04kp+04iQ!#5o>!$+:$!#4~&!#KZf!$Ue$!$&3/!#JGH5!#JG$`!sr-!$[V&1FO2S8<O3!s6'>Q2tO1S8=O2S8>O3S8?!#J~'!~BG!v2&!#JC$0!$I~$!$$9%!#\W$<f2!tD$Q8=O!$v;0!}U&!#JM/!#<P'!#pS$3!#RLH!vkH8<O3S8@!#R31!#Q~F<f0!u9$f0!#Bx%G!#=v/1!ts%p+04gp+04eQ2U!z3%g03>9S8A!~'-6>O!#50&B!$#`%8A!$ID,!sF-Cg05_OS8D!sN-=!sN4Q1lQ8BQ8C!#nt%O3S8E!#xc$[p+04Y!wh'!s%$7g!zu8!#=[-HQ11f4O2S8Ff4!#=_,8G!$j=-S8H!{LcbQ5YQ7|!#;g&8I!#SuB!#T?D!#SQQl!#SQ,!#SSN!s+$J!vw0!#IE$!$0j$Q1<f3!$S'07m!$0l$!$Rl&!sJ%!w,%J!sL$!#SZ1!$P;=f0!$Od-!#SpBTp+04j!#Su'!$1#%!#<u$!$VN5!#53>!#Cw95Kf5!y//K!yM/!sA1L!$pp0S8M!#Czp!#CBD!#Be<7O6S8NO7S8O!#Bh<8O6S8PO7S8Q!zJMg04@\S8!#C7U7!#7p4eQ8<O3Q!#7R$S!#4v'T!#[WR!{&%!s+$K!s+$N!s+$Si2T4__p!#;_$T!y><!#C-'3!#4\%T!s9,5!s9&Uf6O2S8V!#CD%!s3$WQ7lQ2W!{z'<Q1<f4!#8o+S8XO2f9!#\QB!{o%!s+$K!#Ce-!s+$Tf0!|o$G!{o,O2S8YQ88Q!#Bv3!|OAf1!|G+:!#:%%!u2%3N!u2$G!u'&ZO2Q8YO2S8[eg05_jQ8[O1eg05aIS8\Q3Z!sw$p!$7g$p+04Sp+04QQ8D!#7c$Q8EO3g05blS8]!sU2g05dNS8^!s=2!}j=!#dAD!$C1-!#7JD!$;d'!#bO[6q!#i]+Q1Tf1Q6t!#>L8!xN%!#Eh$i!#D20fp!#ul$!#<]'1lp+02>!zV0!$H~16dQ5E!%#;3!#54=!#R=%3Q8GO4!#;$D!$GiD!$FEb!#Nq$W!uR$RO2S8!$whJ!$Fg-!t0?!$Es/!$Bh$!#;Z+!#;\a6sQ1of3f!#;:&jf5O2S8`Q6u!$E/&O!$E,N!#;G4!y>:!#O$$?!#;G'XO8!yM%fsfqQ4k!yJ?!$OJ%8!%,z&g05f1S8a!s1&!#G^&!#p5%8b!sW'7O2S8cO3Q5=!%-G,!t&1!sl$Q8bQ5B!sO&!%-n3!#Yg2!s+/!z\&4Q8F!#YB11Q6i!zmDg05g;S8d!zEV!#X~$rO2S8e!#X#08fO6S8g!{LD!#=_O8f!#X7`i!tr2h!sVB!uJ3i!#5C$!tk:g!tkc!#O:0!sjWe!%&`1M!tVYd!#PjS!vH%i!#3++7O7S8jO8O!%,&dYQ8!%/;3!t%$!#46b8Tg04bRS8k!#ZQ&l!#@=+4!#@=%mQ1lQ85Q8m!#4A&Q8mQ!sY,n!#ZT$!#ua$!#[z$!$SU&m!s;'!#A6$f3!#[l4O2Q8`!sh&3f!$uQ&mf5!s2%m!s;'!sh$6f4!sh5!#5qVXQ4hp+02Yf1f2p+04U!#Ix'B0000g05g_!#np%Z!&[e$Q8ZQ1Z!#Um%op+05>!#D12!#gA@!#JH<6i!#PQ0p!#4q/3!s29O4S8q!#JE~!#JE9!#eG$r!#J&<6O6S8sO7S8t!|JJ!%-%02AO2O3S8u!#IZ+8@!#IO%v!#BPU!s+$!#I<%!#I'3!{S'!%Ix$S8w!{S$Tf4!#e3'4O2S8x!#QQ%!tl%S8y!#Hq%!#\$&z!#Fo%{!#CB<!s+$!#eE+!#HC@f1O6S8|!#H&%1oQ2BQ8ZO2e!z1C!y%E!w\Q8v!w\&8o!w\%}!w\-u!wx'FO2!$'>'!wak!w:'Q8{!tK$S8~!s4$y!t=%!w-HQ!va/1<Q8Z!sq%90Q1<!&ft%2O2eO9p+05=Q4kp+05<!&fQ$!#cx%!%Lf833]S9!tv$!%#b,1!s_,]!#iY,0O!%-^$Qf0Q4hQ8DQ4jQ4l!s/$iQ4mQ!%PH,S92f1O4O6!sq,\!tR-4hO4f0i2U1X!uO$U!s+%i2V2Hw!t3$VffQ2U!$8:+Z!zh$!#O3'4fO2g05iCS93!$8a-!sM26H!sM$jl!#yY$8O3fefaf`fSfQf_f!%2>$!%hw,!#E>&O2O2f3f1O1i2W2Hi!ta$W!s+$1Q10!z&%16Q1k!%[$,!%|;,p+02kO2S9!$B<%!#nM$o!%{b$1!#8V&g03`4S95f2g05lTS96O2Q93!%~A'95f3Q1M!#a@'!s;'4g05n2S97O2Q4h!s@/5g05oPS98O2!$7Q'!sE-6!&Fm$99!#jK3o!&#`,95f7!&F[$9:!#}U%m!#kx23!$rB$!sY-8!&FS$9;!tG79!&F5$9!$E0,!sE/:Q1WO2!tc333!}a$9=!sO,;!&Ln$8Z!sd/<Q1HO!#mC&i!$$EM35O2S9>!$$E<3!%\/335!$+`+h!$$?%9?Q1HO!w}0=Q1K!ta+j!taO6!$-@>33!t^46!t^,i!t^'@Q1K!t^1>Q3w!t^+k!t^O7!t^@4!t^47!t^,j!t^'AQ3w!t^1?Q1Y!t^+l!t^O8!t^@5!t^48!t^,k!t^'BQ1Y!t^1@Q1_!t^+m!t^O9!t^@6!t^49!t^,l!t^'CQ1_!t^1AQ1a!t^+n!t^O:!t^@7!t^4:!t^,m!t^'DQ1a!t^1BQ1c!t^+o!t^O;!t^@!$kN33!$kN+5n!t^'EQ1c!t^1CQ48!t^'60!t^O!$a5?3!$a533!$a5+5!$a5%S9FQ48!t^1DQ1!#|;'61!t^O=!t^@:!t^4=!t^+60!t^'GQ1f!t^$67Q1tfD!t3$GQ1>!&-R$9HO2S9IQ7u!#;p&fE!sI-;O1S9JO2S9K!#7D,!sP'F!sP-sO1S9LO2S9Mp!&7/%!sK%G!sK-<O1S9NO2S9O!v'$!sK+H!sK,4GO1S9PO2S9Q!uX4B!v0$!sZ%IQ8Z!vQ4C!sG$!%?D$+066fJQ!%fc1!#AV$4S9RQ4yO3S9S!$i#5g060nS9TQ2OfLQ4xQ15O1S9UO2fK!$q-1!#]V;!s+~!s+J+02Pf0O1Q94!#?L$30Q1q!#?H&Q95f4Q!#?>55!#?>+S9V!s>,6Q!#?<57Q!#?7:8Q1N!#=O51!#>Y09Q1PO2!#?1%o!x_42O2S9W!sY1:Q1R!tA9;Q1SO2!#?-8<!#?-$9>!#<z1!#>r4>!#>r-kQ9A!#=Y3?!#=Y-lQ9B!#<C3@!#<C-mQ9C!#;,3A!#;,-nQ9D!#9o3B!#9o-oQ9E!#8Y3C!#8Y,60Q9F!#7C3D!#7C,61Q9G!#6,3E!#6,-2!#4MN>!#4M?;!x:4>!#4M+!%kd%!#6&3F!#6&-!$a4N3!$a4?3!$a433!$a4+6!$a4%!#6#0FQ!#5l0GQ!#5Y7HQ!#5F$@!#4E,!#53$!#KA'fJQ!#4x5D!#4x,K!#4x6E!#4x08fLQ9SO4Q!#NP$!v@%;p+06:Q3?O3S9!$6J+Q95fOQ3?!&}A$!#NV$S9Yf7!t3$g!t3-HO2S9Zp+02mO6!sc,N!sc$Q9ZO3S9[!tA0<!tF$Q31O3S9\!tA0PQ31!tA1]f!#:C$!%|q,3IO2S9^!#Jv$6!t~01O2Q9^O3S9_!tA0=!tF$Q1@!%+s$9`O3S9a!tI0QQ9`!tI1bf<!uW$!#3y$!t7-P!sQ$!us%3S9c!t90>!t>$Q2sO3S9d!t10RQ2s!t11ef>p!&6w&3!t1/Q!sQ$!sB$O3S9f!t10?!t6$Q6!vz$g!t10SQ6Z!t11hf@Q1^!#A#$!t/-R!sO$Q1!vK$i!t,0@!t2$Q1xO3S9j!t,0TQ1x!t,1kfC!&h'+xO2S9lp+066!t:/S!s@$Q9lO3S9m!t:0A!t?$Q1~O3S9n!t:0UQ1~!t:1ofE!t:,~O2S9p!{>$!t:/T!s@$Q9pO3S9qQ1lg062SS9r!t7$fTQ9SO!#{C&!#V:&6B!'T-$!'?J%Wf2f1O4!#;H$i2X1npB112Xi2Y1a!s1$Y!$Ug4!#>#$VQ9UO2fU!$TN07Q!tM%BfV!tM8E!tM0Z!tM/!tH%!tC%g0646S9s!s\&DfXQ9S!$hr43BO2O2S9tf1fd!$0x<!#{04D!%Do&9uQ6gO3S9v!#sT8!#f$%2Q8L!%zi,6i!$0|/9wO4S9x!$7K`a!#pg09y!#s-p!sv/!$N'[6B!$N'29zQ8NO7S9{O8Q8PO7S9|!u/D!%x8a!#gC'!x#$}!#~5+1yO2S9~!tj':0!t6C!$mb-!tX]f!$iI5:1!t$f9~!%rn$:2!#u^/S:3!x:ab!$5B,!#k&&7^O2O3S:4!t3+5!%nZ]:4!$%^&KO2S:6O3S:7Q!$js-S:8!t-;!$7fV!t+%!$Gy'Q5TO7S:9Q!%o['!%oG/!$7cd!s+$!$7[<85!#mL$!#me+6Q1jO3f7O2S::!#5G$!s3%;!$'v%4O2S:<!$@c+BO2S:=f6O2S:>!$tp%!sJ$?!sJ&6!$A/+S:@!s;&!%lu$!t$%A!$R[+1<f7!xQ$S:BO!%lz,:B!wh&C!%kp'!$6u$:CQ1<Q1<f8!$9%,:DO2f>!%kv,!#MzO!$9PU90Q7_O2S:E!$VK-3C!$VK03B!$VK,!sC&S:F!w?%!s9$!#Dq$!#xv3!sH,A!wd$!sr&!'?6+!$:Z6!#FS&fXf[p+05>p+05Pp+05Rp+05Tp+05VO?!#m|$O9!#F3%XQ7_Q9tO4Q!#:s'EfYQ9S!$~x03JO2S:Gf2fr!yr<!#:I,!#9jD!#9=D!#7Vf!#6hf!#60D!#5MwL!#5M$H!#4E'I!#5M^HQ!#5B$J!#5B1K!#5BoJ!#5B6L!#5B~!#5BA:;Q:<Q:>Q:?Q:@Q!#4$4LO2S:M!#4$/M!#4$%N!#4$2NQ!#3n~!#3n;MO2S:O!#3n/D!#3n':F!&^;&!#3d%P!#3B+Dp+03E!#3d>B!#3d'C!#3dKYf\p+05?p+05Qp+05Sp+05Up+05W!#3d3YQ7MQ:G!#3d-FfZQ9S!%4'03!wM$Qf3fu!#3d~!#3d~!#3d~!#3duI!#3d$R!~g+S!#3d^R!#3d%T!#3d1U!#3doT!#3d6V!#3d~!#3dbIO2S:W!#3d/W!#3d%X!#3d2X!#3d~!#3d<JO2S:Y!#3d/E!#3d+P!#3d%!s9%S:Z!#3B+Ep+03F!#3d>C!#3d'D!#3dKZf]p+05@!#@E1p+05X!#3d3ZQ7JQ:Q!#3d-Gf[Q9S!%{#/f4p+01M!#3_~!#3_~!#3_~!#3_t6J!#3_$[!}\+!#3\\[!#3\%\!#3\/!#3Yo\!#3Y6]!#3Y~!#3Ya6!}f$^!#3Y/^!#3Y%_!#3Y2_!#3Y~!#3Y;6!t[$`!#3Y/F!#3Y+Z!#3Y%!s9%S:a!#37+Fp!#eB$!#3Y<D!#3Y'E!#3YK[f^p+05A!#@:1p+05Y!#3Y3[!&/B2!#3`'Hf\Q9S!&0I$f5p+01Q!#3Y~!#3Y~!#3Y~!#3Yu8!#3Y$!#`i':!&J{^:b!#3\%d!#@:1e!#3_od!#3_6f!#3_~!#3_b8O2S:g!#3_/g!#3_%h!#3_2h!#3_~!#3_<AO2S:i!#3_/G!#3_+a!#3_%!s9%S:j!#3=+Gp!#s-$!#3_<E!#3_'F!#3_K\f_p+05B!#@51p+05Z!#3_3\!&<c'!#3X'If]Q9S!%1]-!$M&'6p+01T!#3f~!#3f~!#3f~!#3fC!&[Ja!~{%k!~{2l!~{pk!~{7m!~{~!~{X6!%K''<f7!~h&n!~h3n!~h~!~h=!%:H-:o!~o0H!~o,j!~o&!s9%S:p!~M,Hp+03I!~o?F!~o+G!~oL]f`p+05C!#?K1p+05[!~o4]!~W7!~}/Jf^Q9S!&Ii$f7p+01V!x/6!#y:$9u!%]q,:q!#y%76hf4!s708G!%',/!%1`-:r!&u6-!#yQ&!sT:O4S:s!#yZ`o!#wc0:t!#4?C!}-:!#3=9t!#3=B9zQ8sO7O8!#y+$:u!tOD!uF@^Q!%4G/:v!sua!#AM$o!su+w!suD!&o:f7|Q!&o/3S:x!#Chu;!#Ch$y!t3+z!#Ch^y!#7k%{!#7k1|!#7ko!t+$!$e|'!sSA!$b%$!uV+O7S:}!#8=7!#8;W!$fo:1Q!$fb%5Q!%0P/:~Q!&f[$4O2S;0Q!#x''4!#w_,;!%@G&7!&eA$;2f5O2S;3!#Df/6!&%+$;!&e^/;4!#8|$;5!#8|1;5!#wb%6!#wb,;6O!%:l%Q;6!$c:$;7Q;4O2!#9JT!#9D<!%N{73I!#8{+p!#8{%!s9%S;!%NO+3Ip+03J!#8{>G!#8{'H!#8{@f^fap+054p+05Dp+05Zp+05\O<!#8l1^!&[1'!#8^'Kf_Q9SQ!&cJ-f8p+01X!xh6!#8R,!#7BD!#6mD!#5fD!#59D!#4df!#4+D!#P'<!#OHw!~^P!#:~';9O7S;:!~a~!~a/:~Q!~D%;1Q!}v58O2S;!&oi-Q;;!}v&<!}v3<Q!}d';7Q;;!}Y~!}Y+J!}Y+;8!}Y&!s9%S;=!}7,Jp+03K!}Y5S;>!#C{,!$R&$;?!~F&!}_@_fbp+055p+05Ep+05[p+05]!}_4_!}G0O4g065bS;@!}k&Lf`Q9S!&$$$3Kf9fm!#[{~!#[{~!#[{~!#[{t7\O2O3S;A!}%+B!#?9];A!$xM&0O2S;CO3S;D!#?D0;E!#3dn!t+%!#P11;F!#uB~!#uBb\O2S;G!#3N/G!vN&H!#3N2H!#uB~!#uB<]O2S;I!#3e/K!#3e+=!#3e%!s9%S;J!#3@+Kp+03L!#3e6K!#>e,!#3e%L!#4R%!#PCI`fcp+05F!#\&+p!%a{&^!#PC-=Q1tf`!#3P&O4Q!#3j'MfaQ9S!&5/$3Mf:fp!#3j~!#3j~!#3j~!#3juZ!#3j$M!~b+N!#3j^MQ!#3_$O!#3_1P!#3_oO!#3_6Q!#3_~!#3_bZO2S;R!#3_/R!#3_%S!#3_2S!#3_~!#3_<[O2S;T!#3_/L!#3_+J!#3_%!s9%S;U!#3:+L!}i$!#3_6V!#@k,!#3_%W!#4L%!#3_Iafdp+05G!#\r+p+05]p+05_!#3_3a!#3E&!#3_-NfbQ9S!&B'$3Of;fs!#3_~!#3_~!#3_~!#3_uW!#3_$X!~b+Y!#3_^X!#3_%Z!#3_1[!#3_oZ!#3_6\!#3_~!#3_bWO2S;]!#3_/]!#3_%^!#3_2^!#3_~!#3_<XO2S;_!#3_/M!#3_+U!#3_%!s9%S;`!#3:+Mp+03N!#3_6!$&N,K!#3_%b!#4L%!#3_Ibfep+05H!#@;1p+05`!#3_3b!#3E&!#3_-OfcQ9S!&O#$3Qf<fv!#3_~!#3_~!#3_~!#3_uU!#3_$c!~b+d!#3_^c!#3_%e!#3_1f!#3_oe!#3_6g!#3_~!#3_bUO2S;h!#3_/h!#3_%i!#3_2i!#3_~!#3_<VO2S;j!#3_/N!#3_+`!#3_%!s9%S;k!#3:+N!~'%!#3_5!'tj+3L!#3_%!#4L&!#3_Icffp+05I!#@;1p+05a!#3_3c!#3E&!#3_-PfdQ9S!&[{$3Sf=fy!#3_~!#3_~!#3_~!#3_uR!#3_$n!~b+o!#3_^n!#3_%!'[s0S;q!#3_op!#3_6r!#3_~!#3_bRO2S;s!#3_/s!#3_%t!#3_2t!#3_~!#3_<SO2S;u!#3_/O!#3_+k!#3_%!s9%S;v!#3:+Op+03P!#pt>M!#pt'N!#3YKdfgp+05J!#@51p+05b!#3Y3d!#3?&!#3Y-QfeQ9S!&hq$3Uf>f|!#3Y~!#3Y~!#3Y~!#3YuO!#3Y$w!~\+x!#3Y^w!#3Y%y!#3Y1z!#3Yoy!#3Y6{!#3Y~!#3YbOO2S;|!#3Y/|!#3Y%}!#3Y2}!#3Y~!#3Y<PO2S;~!#3Y/P!#3Y+v!#3Y%!s9%S<!#37,!}i$Q!#3Y>N!#3Y'O!#3YKefhp+05K!#@/1p+05c!#3Y3e!#3?&!#3Y-RffQ9S!&vY$3Yf?p+01D!#3\~!#3\~!#3\~!#3\uGO2O3S<1!~_'<2!#3\]<1!#3\$<!'ss0S<4!#3\n!t+%!#3\1<5!#3\~!#3\bGO2S<6!#3\-<6!#3\$<7!#3\1<7!#3\~!#3\<HO2S<8!#3\/Q!#3\'<0!#3\%!s9%S<9!#3:+Qp+03R!#Lp5<:!#@\,!#Lp$<;!#4I%!#3bIffip+05L!#@81p+05d!#3b3f!#3H&!#3b-SfgQ9S!''X$3[f@p+01G!#3b~!#3b~!#3b~!#3bf!$1t&S<<!#3L]5v!#3L%=!#3L1>!#3Lo=!#3L6?!#3L~!#3La4tO2S<@!#3L/@!#3L%A!#3L2A!#3L~!#3L<EO2S<B!#3L/R!#3L+9!#3L%!s9%S<C!#3#+Rp+03S!#3L6D!#@O,!#3L%E!#49%!#3LIgfjp+05M!#@'1p+05e!#3L3g!#32&!#3L-TfhQ9S!'8A$3]fAp+01J!#@0~!#@0~!#@0~!#@0uC!#@0$F!~e+G!#@0^F!#3b%H!#3b1I!#3boH!#3b6J!#@0~!#@0bCO2S<K!#3b/K!#3b%L!#3b2L!#3b~!#3b<DO2S<M!#3b/S!#3b+C!#3b%!s9%S<N!#3=+Sp+03T!#3b6O!#@U,!#3b%P!#4O%!#3bIhfkp+05N!#@'1p+05f!#3b3h!#3H&!#3b-UfiQ9S!'E@$3QfB!%&<~!%&<~!%&<~!%&<G!$X4b!~w%Q!~w0!~tpQ!~t5!$tp~!$tpb;O2S<!$3//<!$3/%<!$3/2<!$3/~!$3/=BO2!~n0T!~n,N!~n&!s9%S<T!~I,Tp+03U!~n7!$3Q,R!~n&V!#3[%!~nJiflp+05O!#?M1p+05g!~n4i!~T'!~n/Vfj!~n$A!tG$fCp+01P!#?R~!#?R~!#?R~!#?Ru@!#?R$W!~\B!#?OFW!#3V%X!#3V|X!#3V~!#3Vs7@O2S<Y!#3V/Y!#3V%Z!#3V2Z!#3V~!#3V<A!#3V1U!#3V+T!#3V%!s9%S<[!#31+Up+03V!#3V6\!#?k,!#3V%]!#4C%!#3VIjfmp!%[~&!#?A,p+05h!#3V3j!#3<&!#3V-WfkQ9S!'^>$3gfDp+01S!#3V~!#3V~!#3V~!#3Vu=!#3V$^!#K,'_!#3Y^^!#3Y%`!#L&1a!#3\o`!#L&6b!#3_~!#3_b=O2S<c!#3_/c!#3_%d!#3_2d!#3_~!#3_<>O2S<e!#3b/V!#3b+[!#3b%!s9%S<f!#3=+Vp+03W!#3b6g!#@_,!#3b%h!#4O%!#3bIkfnp!%[|&!#@5,p+05i!#3b3k!#3H&!#3b-XflQ9S!'k=$3ifE!%&4,!#3b~!#3b~!#3b~!#3bn6YO2S<iO3S<j!~h+k!#3e^j!#3e%l!#3e1m!#3eol!#3e6n!#Lv~!#Lvb!w/$o!#3e/o!#3e%p!#3e2p!#3e~!#3e<<O2S<q!#3e/W!#3e+f!#3e%!s9%S<r!#3@+Wp+03X!#3e6s!#@n,!#3e%t!#4R%!#3eIlfop!%[}&!#@D,p+05j!#3e3l!#3K&!#3e-YfmQ9SQ76p+03kfFp+01Z!#3e~!#3e~!#3e~!#3ee:k!~O+!%C9^:k!#3L%!+wU0S<w!#3Lov!#3L6x!#3L~!#3L\:n!#3B-:n!#3B%y!#3B2y!#3B~!#3B<6O2S<z!#3B/X!#3B+r!#3B%!s9%S<{!~u,Xp+03Y!#3B6|!#@N,!#3B%}!#4/%!#3BImfpp!%[f&!#?|,p+05k!#3B3m!#3$&!#3B-ZfnQ9S!+d/,fGp+01_!#@+~!#@+~!#@+~!#@+uM!#Lh$!&;j'=0!#@%^~!#3[$=1!#3[0=2!#3[n!t+%!#3[1=3!#@%~!#@%bMO2S=!%>'/=4!#3e$=!%>'2=5!%[k~!%[k<NO2S=6!#3e/!'ez+<{!#3e%!s9%S=7!#3@+Yp+03!'es6=!%>J,!'es%=9!#4R%!#3eInfqp!%[l&!#?|,p+05l!#3e3n!+pT/!#3h+[foQ9S!+qM/fHp+01b!#3j~!#3j~!#3j~!#3juHO2S=:O3S=;!#f/d=;!#3j%<!#f/{!t%%!#r_~!#r_p!v~$=!#3d/=!#3d%>!#3d2>!#3d~!#3d<I!#f/1Z!#3a'=7!#3a%!s9%S=?!#3<+Zp+03[!#3a6@!#@m,!#3a%A!#4N%!#3aIofrp!%\^&!#@C,p+05m!#3a3o!+}k2!#3c'\fpQ9S!+~E$fIp+01d!#3\~!#3\~!#3\~!#3\uDO2O3S=B!#?K'C!#3\^B!#3\%!%@,1=!%@,o=!%@,6=!%@,~!%@,b6DO2S=!%@,/=!%@,%=!%@,2=!%@,~!%@,<6EO2S=!%@,0[!#3e+?!#3e%!s9%S=!%@,,[p+03\!#3e6!%@,,Y!#3e%L!#4R%!#3eIpfsp!%u1&!#@C,p+05n!#3e3p!,2e'!#3^']fqQ9S!,3K$fJp+01g!#3^~!#3^~!#3^~!#3^u>!#3^$!%@+'=!%@+^=!%@+%=!%@+1=!%@+o=!%@+6=!%@+~!%@+b6>O2S=!$3{/=!$3{%=!$3{2=!$3{~!$3{<6?O2S=!%@+0\!#3^+!%@+&!s9%S=!$3Y,\p+03]!#3^6!%@+,Z!#3^%W!#4K%!#3^Iqftp!%ux&!#@@,p+05o!#3^3q!,?k&g067NS=XQ!,Il%p+06^frQ4{Q9Sp+06Dg0567S=Y!&qe%^fr!&qe7`!&qe/u!&qe:fKfJO4Q11g069=S=Z!,K,$2g06:dS=[Q9SQ4{f1Q=Yg04cIS=\!'2x$Q4{O3S=]Q4Ag04boS=^!y8&4rQ8ZO2!wc&1<Q!,ti$2S=_O2O2S=`!yE$!yd%!vW+!sY1!s>,4tO2S=a!s`%b!s`-O!s`63C!sN%c!sN-X!sN7N!sN%d!sN-i!sN/S=e!t[-!sA+!,yQ,O2O2Q8!,~-$2O2!|n3!'[E9!%zF&3!%zF0p!'Zw:S=f!%zF$!s7,g!#9-B!#5Z:!#7@9!%y0G1O7S=hO8Q8sO7S=i!#7t`rQ5!%h$Q5s!sS&O7S=j!#5pS!#5d&!wk28x!xk'Tf!,hg%=kQ8{!y>%!'Vb$=k!+,g%!#4y,!#4U6!#4I%S=l!%f^1_!#48'!#45$^!#45%m!s6&!sF%S=n!#3x+_p+03`!#4E6o!sK,]!#4E%p!s{%!#4;5fwO6!#3n%3Q2WQ=`Q!}t,zO3O2eQ=]eQ4@!,&$$=]g06<US=qQ4y!~d$!sH$q!~b%O2ef0O5i2Z2Hx!vn$Z!s+$BO9g04dlS=rQ16Q6!,_J$UfrO2fK!|J7p+06@O3!#4H%s!|m84fL!}p-!'2o-6B!sa+t!sI7O4fM!~{-3Bp+06D!sZ+u!sB0O4fN!'[A$p+06F!sL+v!/CL&g06>>S=sp+06cfw!#7&%HfPQ=Y!#;;%1<Q2nQ1TQ3ZQ2nO2S=tO2S=u!#3v-!s>%vO2S=wQ4A!#<~8!-#8%F!&-g,=x!#3G'!%u;~!%u;p!%tq,8!#Bm[!%h\%!vV$y!+fR&^Q=yO3O3S=z!#3H08PO7S={!#Apa!#AjE!%ss-!xj$f6!#3>%|f4O2S=}!#AA&uQ!%~H$5!'g<$=~!+B{%f;O2S>!#AA^!#A;2=v!#3v/b!#3v1a!s6&m!sC,S>1!#3N+bp+03c!%#j>`!%#j'a!#A4@fwfzp!$fV&]p+065!%sU&Q4!#@k$?lS>2Q2nQ=tQ9SO3eQ>2g04^lS>!/Yj$4`RQ>3O2S>4!sG%O6Q28fwO1g06APS>5!t;$p+06dfxQ9SfQ!~@$!ws6!|L~!|L~!|L,!#M%E8u!#Kn&>6!{dj!{[A=}Q!#J;'5!'qU$2S>7!{5e!#;|1c!{++>1!zz&!s9%S>!#nk,cp+03d!#;o5>!${U,a!#;o$>:!{g&!{$@xf{p!$at&^p+066O;!{$&!un%2BO2S>;!'q3C!#C-D!#A|-!#CP9m!xzJ!&H\0O8S><!#AZZS>=!#A]6oQ1<f1!+H?1!/0u$!xXF!#AS&>>f0Q>9Q!wR'!wH7{p+064!'|q&Q1oQ3!/+`%>?e!#<e/1GQ4fO2S>@!#J\/G!zR%A!#<W'!wkj!#:k\8@!#:n%!-ED%!#F|R8@!#F|+>B!#F|m!vi+8z!tj$!#Fz-8z!#FrK>C!xEFO6S>D!#8[,Q>2!x0%Q9SO3S>EeQ>E!xO2!/dh2{O1S>FO2S>G!&18$>H!xi/>!xi&I!xi~!xiR!#]J1>FO2O3S>JQ:6!xwV>J!xw-K!xww!~D$!w%%L!w%$!y%/>L!y%MMQ!x\4!w{$!x\&NeQ>N!x\A7YO1S>OO2S>PQ4HO2S>Q!x\0P!x\%R!x\~!x\b!%IX$>S!~]'!u;$T!xgWS!xg-U!xg}!w4$V!-bb$!xg/V!xgMW!xg6PQ4H!xg&XeQ>X!xgA33O1S>YO2S>ZQ1Z!s6&[O2S>\!xo0!-i%$>]!xo~!xobY!xo%^!s6'[!#8NW>^!xl-_!xl}!w9$`!tt$!xl0`!xlMa!xl6ZQ>[!xl&beQ>beO<!/o1'xO2g06C@Q!--:+6efyQ9SfR!#IN~!#IN~!#INCu!#HyhS>c!#H|D8`!#HjdS>d!#Hm1d!#Hm+!&EK&!s9%S>e!#HH+dp+03e!#Hm6!$_6,b!#Hm%g!#IZ%!#Hm?yf|p!$ws&_p+067!#Hm1!sQ+O2S>heQ>=Q!#EK$fQ!t0'!s~7|!#Qc$7S>i!su&>?!#IYC!'[u63Q!#f0&!#fi,!&a>+!#f:p!#xp,!#es'!s8+7c!#Iy\j!#Iy6m!,F~%!w0%f2!#IpPk!wK<O!wK03!#Ip-1!/c/0>le!{W6!+V\5BQ!,~g+>m!#_7,>n!#kX:5!'`v&9w!wmE!#}1~!#}1N!#:0Fo!']:5>!+^o`!']+%!&eE&!sr,!s[?!'`=%!#|G'>pO!#{1oS>q!y39!#{'-!#Q~$5!&`U,>r!s;&8!'Y6$6O2S>sQ1oQ63!#Q,%t!#6@C!#6FB!#z\/S>u!{r1!#yHJ!#5S%_p+061p+065!#5X$=!|?-!,[}-2GO2S>v!u<&weQ>w!#BW069Q1Z!+,D$>xO2S>y!#B=-69!#B=$z!#B=~!#B=P:b!#B#&x!#B#4;9O7S>{!#5L\|!#AXC68O2S>}!tM$!#AX/}!#AXL~!#:+EO6S?0!xD&!#A}&69Q>x!#A}$?1eQ?1!x:-76!x#%:oO2!#mv;1!,$%/!$3F~!$3Fp!$2Z,:mO!$/C~!$/C<;3!xx+f5!#Rv$;6O2f<!$-_E!~uJ!s+$Tf0Q:o!~{h!~v,!#Yd'!~x+!#T5&?2eQ?2!~s2?Q20!+1b$2Q=T!yg~!yg~!ygK=Q!yg~!ygJ!yj%6>O2!w?%!yo|=T!yoz!yI$!yh&3eQ?3!yh2AQ6{!yh':i!yh~!yh~!yhK!#:{e6{!#:{'!$>#/!zi~!ziQ8O2S?4!xC%!#5]|i!zl{AQ6{!zl&5eQ?5!zl2K!#c~%!zl$`!#<?~!#<?~!#<?I]!yk~!ykQJO2!#<G~f0Q:`!yh{K!#<@+6eQ?6!yh2N!#<@-6!#<@~!#<@~!#<@I3!yh~!yhQM!#<@~!#<@$6!yh{N!#<@+7eQ?7eO!-kh-fyO3g06DgS?!/o3$p+06ffzQ9Sf!$I\$Q>cQ!#`D3e!#`D+e!#`D%!s9%S?!$%f,ep+03f!#`D5?!%~=,c!#`D$?;p!#a1$!#`D?zf}p!%La&`p+068!#`D'!#`2-?:Q!sv'!sl7}p+066O7S?!$2r&!#~O%>zQ4AQ>|Q>~!slFO6S?!w50!#Md%O9!0XS'zO2S?>g06FWS??Q!-<s/49p+048p+047p+046p+045p+044p+043p+042p!-q_&0p!-qn%3np!-q}&lp+03kp+03jp+03ip+03hp+03!y]$f!wI+d!w-$OGS?@p+06gf{Q9SfTp+03X!xM8f!xM+?!%w>&!s9'!w}'!t+$g!xJ7A!#f5,!xJ&B!tY$!xJB{f~p!%EI&ap+069!xJ9AQ!sv'!sl7~!{m%7S?C!xJ->jQ>k!sc<O!sc05O7S?!#n9&>leQ>qQ>u!sc1!}WK!uJ&!uE$3!th$!uO%!yM'!#YB6!sn,4HO2S?E!$,j/!#hd+O2S?F!#t_~!#t_QiQ!#z/W!,3d+7S?G!#tAuf1!#y|2f1!#Y[K?H!z1FO6S?I!#6v1!x4/!#6}%JeQ?J!#zO4!#SR'1ZQ2uO1S?KO2S?L!%E4$?M!xm/?LO2S?NO2S?O!#Lj~!#Lj~!#Lj~!#{~3?KO2O3S?PQ<iO3S?!%pv5S?R!#?O~!#?ON?KO2!xe$!#?O'S?S!#?Rs?N!#4yg9!#?R3!zr$!{S&TeQ?TeO>!/}s-?@f{O4S?Ug06H@S?V!-V#&A!$SW$hf|Q9S!$Su91EfUp+01A!|O1!sR+!/w]$1!0Rf2?WO2S?X!#6B/X!sE-!|r$ZQ4Ag06Ii!,S|,6;O3g04N=S?[!t>&3NQ1!-#g,g06KLO!,`p'!vT-2eO2!t51\O2O1S?]eS?^Q?]!sw,4rO2Q?\O2S?!%?f<!#x~>8F!,}518!,`0/!+U{/?`!,J[J!$`J\!+T4'!~MC!,f=,!#9l^g03S@S?aQ11Q7eQ5fO3O3S?!$K[$!$4[&S?c!#XG%S?d!~D~!~D+!,^8,1<f2!z\-f3!yI$!,^9fS?ef0Q?!+210i!$S|1h!#Hf%!%U@&!sF%S?!%aZ,ip+03j!#CR6h!sK,g!#CR%!#E<$!#338!}-'!+j6/1B!,_=+S?j!#3:$i2[3ZS!/8J$[f0!,pe%[!#<,+!~6+?W!$T+%;!0yE1|!#3/;O6S?kQ!#3e3if}Q9S!0y{<fVp+06F!#3f0g!#3f6!0\i,?!vk$m!#3f/!0aq,?nO2S?o!#=B>1!,q_5!$+90!-0M7Jf6!~8/p!s5/!'fq0!,^-5!s6&K!s[/!$,+G!}H@X!'gA0?q!#>tC!#3kO!sv/!$m7<PO7O8!%<-%!tLB!uC@!$~#$X!$$$3!srV!,lG$8!/YDh!$O-$_!'fn+!,SK4!v;9?c!,LJ::O6S?rO7S?s!#A@gL!#6$M11!+]9%!,T@$19Q11f7Q1jO3f8O2S?!$%j%!s3%uQ8`Q1oQ8Jf7O2Q>s!#6b+5!#6b-6!#=,$<Q1<f7!-#x-f=O2S?v!#B2cL!#744f0Q?n!#71/h!#711g!s6%?!$9j,hp+03i!#6y6w!#Sr,!#6y%x!sk&!#C8@!0Dd+!#46&f}p+01Ap!%r&&m!#@m$>!#Ky2!#5B'?l!#6r9}!119>S?y!#6s%20p+06jf~Q9SQ22Q4Up+06ffWp+06Q!$np0!+pX%Q4UO2S?zO2S?{!$np/2O2S?|O2S?}!#La~!#La~!#La~!#La321!#La$~Q!#AK$;C!$O[&UO2O3O3S@0!#Lt5@1!#Lt~!#LtN21O2Q?z!#Lt-@!#eHt?|Q?hQ!#@]&!#LtJ~!#@_$!%nu%66p+06<!#Lw322Q?z!|Q/!1Ch$~!{r-O6S@3!#@2&wp+06kp+01@Q9SQ1}Q4Z!#M#$Xp+06S!#?y0}Q4JQ1wQ4ZO2S@4O2S@5!#?f/}O2S@6O2S@7!|@~!|@~!|@~!|@71|!|@$@8!|@&!s<&wO2!|H'Z!|H'9!|H7:!|H~!|HP1|O2Q@4!|H0;!|Ht@!%`A0j!#gS+g!#;/%!s9%S@<!#:b+jp+03k!#;/5@!'m2,h!#;/$@>p!#Ko$!}KI!|F$p!/>j%5ep!#e=&=!$3~4}Q@4!#:y/w!%9[$1@!}'-O6S@?p,3HKW!-[|$1BQ9UO2S@!t4$A!#l,%>p+04=p+04<p+04;p+04:!#lF|OGS@Ap+06jp+06i!tx$!up'3gf~f}!-J&&:!u%'Q3>!%<=%9!-FS$93O!,1T&@B!sU&93Q@B!-GM%93O2Q95!sf%3>O2f|O6Q95Q@@!s5$g03aSS@C!t/0!-Gg'!tG-4R!tG%8!,aZ%S@D!sK'jQ@D!-KL&j!t=-4RO2f{!t=+4RO2Q!t8-4RO3O6S@E!t;52r!u\1!049$!tE%F!sU&2lQ@F!tE&4h!tE-2rO2fz!tE+2r!tE12r!uW930!tB1!,Eq'!tG'G!sZ'!#As%@G!uk'!sP&2S@H!w2,0O2fy!w2,0!tT130!tT92CO3S@I!tW0!#^R-1V!zj&?!zo~!zo6OGS@JO1S@KO!-ML'S@L!u7'!,A-04:O2S@MQ@L!v@'!u92@AO1S@!%@w$@O!x$,CO2S@Pfx!x',!s8$Q!x-0!v@$R!v[71y!x12TQ1`Q!u-%S!,CD/Q!u>$!u@-T!st'T!vS$!,Cq24:O2O2Q@T!uG'!t$%!u=$U!t$2!uM$!zN-1yO2fw!uI+1y!xx11y!xx:DO3S@VQ!z67!y~-2DO2S@Wfv!vR,!s8$X!vR0!sr$Y!~68FO3Q8:!s?'!#ny'8:Q8;!~%,FO2fu!~%,F!~%2F!u:91zO3Q!y<+!y$%!x^-1zO2ft!v8,z!v82z!s|:!-cN&S@Z!|73!#9B+>Q1?Q7TO1O1S@[O2S@\!x],]!s|&8ZQ@]!#=,2!%&M`!#uv?vQ6w!#@:2@[O!,tD+S@^!#v/m!v8$Q8{!#v2$!t7%!#>c?!#u{&@_!#~~1k!#>Q'@<!#>Q%!s9%S@!'^7,kp+03l!#>Q6!'^7,i!#>Q%bp+03j!#>G6p+01DO6S@c!#>+%!yG+!05T'@dfs!yO,!s=,e!yW0!y?,f!y_8~!#<;1p!y8,g!sU&9pQ@g!#<;&p!~5/~O2f\!tR,~!z{2~!#:|$h!tE6x!tE2l!tE,i!tE'lQ@i!tE'l!tE/xO2f]!tE,x!tE2x!tE%j!tE56Z!#5t1^!tE,k!sU'^Q@k!#5:&^!tE-6ZO2f^!tE+6Z!tE16Z!tE%l!#4v5sO3S@m!tH/@S!tH,n!sX%!#6t$@n!tJ&@U!#=g-sO2S@of_!#59+!s8$p!#59/!t5$q!xU79`!uo2bQ@J!#=p-r!tR,9Q@r!uv'b!#8/%s!tZ-9`O2f`!tW+9`!u~19`!#?C91!#:84!0xZ-!#:B$t!#:0-u!sl'!,T&04;O2Q@u!#9~,!sn0!u#$v!#9v/31O2fa!#?p+1!#?p11!u%:?!u%2!#jY-!ty1w!sd'!,W@0!ty%w!#>B,!sf,!tq2?O2fb!tq,?!tq2?O3O6!#7MB!#jp5!#j<2!s<26i!-3q2!%X:/!ssB!sm,h!sa3O4S@x!#w6p!#Rb@WQ11Q7F!,Lv1!#j{B!szF32!sz381O7!%Yc&@y!#;>H!#iY%!%9a&9HO2O3!#;Q5!1t0/[!/Ef'@zO!-1-x9!s2$<Q8z!tb$!#;m%z!#;mJQ!#:?'!sp%9I!#?j0@zO2S@{O3!,Yh%9IQ11!+?a$p+01Cf0Q7u!-0C'jQ@{f0O6i2\3H2!-RE$\!{[C!y}E!wj[J!wj=2?O1S@|!w[~!w['J!w[+|!w[\K!w[2|O2S@}!w[,K!w[4!$xf+!wb'iQ@}f0!%]I%!w[~!w[CL!w[=3YO1S@~!w[~!w['L!w[+~!w[\M!w[2~O2SA0!w[,M!w[5Q!#RX%@p!#R]~!#R]3OGSA1!xy-hQA0!xy~!xyLN!#6B?7NO1O1SA2!x~~!x~'N!x~'!t<%!x~XO!x~1A2O2SA3!x~,O!x~3p+06l!w[+gQA3!w[~!w[LP!w[AQ!w[%4!w[~!w['P!w[+4!w[\Q!w[24O2SA5!w[,Q!w[3!#XX01VQA!uf$6O2!wp+fQA5!wpz!#SA\Q@_!us38ZQ@\!ua+8Z!ua5!#]j-!uY0eQ@\!uY,Q=YQ28p+0!#|`$l!%{M'1A!%l8&SA7!s?2!%&G/4SA8!sF3!%ms6SA9!sM3!#Sb'!%n},SA:!sM$!%@t$!tg%2SA;!s;$!0H7-1AO3SA<!s>$K!sS1=!/F/31A!$#/?A>O2SA?O2SA@O2SA!sl$BO2SACO2SADO2SAEf8Q=YQA7QADf9!s1$8QACf:!s1$9QABf;!s1$:QAAf<!s1$;QA@f7!s1$<QA?f6!s1$=QA>f5f2O4SAF!$4v$!s$'!uD$!wU+AEO2eQ!2>y/!uo+GeQ=Y!&%:$!uV%76p+04>O4SAHQ!/wD,1A!&h]$4=O4SAI!sA3>p+04<O4SAJ!sA3A!#e2$4SAK!sA3Bp+03hO4SAL!sA3Dp+045O4SAM!sA3Ep+044O4SAN!sA3Hp+043O4SAO!sA$7!sA,!,T<-42O!vU$P!sK3!,aG-41!sK%Q!t33Pp+040O4SAR!sA3Sp+03oO4SAS!sA3Vp+03nO4SAT!sA3Xp+03mO4SAU!sA3[!#\[$4SAV!sA3]p!&`o$SAW!u:0!,wP3jO!ue&XO2SAYO2SAZO2SA[O2SA\O2SA]O2SA^O2SA_O2SA`O2SAaO2SAbO2SAcO2SAdO2SAeO2SAfO2fB!z@$IQAffC!s1$JQAefD!s1$KQAdfE!s1$LQAcfF!s1$MQAbfG!s1$NQAafH!s1$OQA`fI!s1$PQA_fU!s1$QQA^fV!s1$RQA]fJ!s1$SQA\fK!s1$TQA[fL!s1$UQAZfM!s1$VQAYfN!s1$WQAXfOfW!{}1!s$5!vr36Q1p!#V^$Ag!sD5<g06LjSAh!sI&i!sI5>Q2!#lh%Aj!sD5Ag06NKSAk!sI$!sF5Bg06OmSAl!sF:DQ2i!t+&m!sD5EQ2!u3'n!sD5HQ2g!sD&o!sD&!|+7g06QOSA!so'qO2!sS5M!sS-RnSAr!sS&s!sS+!|</g06TMSAt!sK&u!sI5Sg06UlSAv!sI&w!sI5VQ2X!sD&x!sD5XQ2[!sD&y!sD5[Q2!#o,%Az!sD5]Q2Z!sD&{!-Y;,1!|X3g06WKSA|!sR&!&,i$4!#om$!s$=e!00:-@A!t#$O4ef4f0f1f=OWi2]5HlenspB212]i2^6Hcode!s6%^i2_3Hin!s3$_i2`3HOB!s3$`!s+$7i2a2HK!s2$ai2b3CST!s3$bi2c3FRM!s3$!#>3$\i2d4Wstk!s4$di2e2W!0f1$ei2f3Wob!s3$fi2g2Ww!s2$g!s_'h4Cp1!#>&$hi2i4Cp5!s4%ii2j4Cp6!%;s$ji2k6Cp714!#U0$ki2l6Hmode'!s6$li2m3F6!/I[$mi2n3F6!sn%ni2o3F6!%KA$oi2p3F6!-zl$pi2q3F69!s3$qi2r3F7!t<%ri2s3F7!$MZ$si2t3F7!tF%ti2u3F7!t6%ui2v3F7!t6%vi2w3F7!t6%wi2x3F7!t6%xi2y3F7!t6%yi2z3C6!st%zi2{3C8!sM%{i2|3Cp!tP%|i2}4Cp4!sA%}i2~4Cp7!/kn$~i303F!s3%30i313F73!s3$1i326SREST!v4$32i332HWpB0133i342HA!s2$4f1f0O2n21010!s#$12!s/&!-28:U!$'x$A~!2HB1ei352H!uR$35i363H1!u8$36i373H1!tt%7i383H1!tt%8i393H1!uy$39i3:3H1!vo$3:i3;3H1!vb$3;!-pr$!s+~!s+^i3<4WHY2!vm$<i3=4WHY1!s4$=O4i3>3Hw0!s5$>i3?2M'!s2$?i3@2R!s2%@!-co/!#I5$!18T&95f4!2,a%GO3Q!-J`+!+vm-!-Cz':p+02n!s6,;p+05a!s6,<Q9WO3Q!-`w1!-Hn+h!-DSN4!-DS?!0WY3!sV$!-U7%g!-DS&!-J%1<!-J%-iQ9?!-J%3=!-J%-jQ9@!-J%3>!-J%-!-K7$!-J%1?!-J%-!-K7$!-J%1@!-[\-mQ9C!-J%3A!-ZF-!-K7$!-J%1B!-J%,!-K7$!-Hn2C!-Hn-!-K7$!-G[$4QQ1ofC!$0\$4PQ!1X$$hO2Q!1X~$!s0$9Q11fFf!,[/'!#9g$fHQ6IQ4hO!0b-%fIQ7AfH!s5+JQ7B!s5%7Q1tfK!,ZG2!-GI-g06X!%Z:,!#yW-GO3!-Gd'9XQ9Yf:Q!-Fy+!-Fd'9\Q9]f=Q!-Ey+!-Ed'9aQ9bf?p!-E,-!-Dn'9dQ9efAp!-D?-!-D$'9gQ9hfC!-CQ,!-C<'9jQ9kfFQ!-BX+!-BC'9nQ9ofHQ!-A_+9q!sA&!-qG/!#=M&6AQ6I!-q@+p+01G!-qC/92fQO4O6!sX,@!wA+!s~7!0q`5!-YB$!1BJ'!1B&'!1Aj'!1AK<f1O4Q!1A6+O3O4SB0!tz$P!t#a0!t#&SB!1=L+2!u{,P!u{3R!u{%!uUq!ve%!uV/SB2O4SB!#v%$PQB2O2!w,71!1_F+2!1J~$!u0+R!u03S!u0$!&IS%j!|e&oQ4!$VZ$!t-9!&SA'D!vQ1!t5+5d!t53T!-wD/6C!u\3!t46!&GL$!x>&Up+06E!u@-5j!t13U!t1$!s\&3!s\,DO2Q1l!&U[%EfY!w6&9R!w?36IQ6Y!#7t$!wV92l!y,+4O3SB5O3SB6O!&VP3G!&VP/\!&VP:!/y=5uQ2Of[!-JT$!2OO1<!u8&Gf[Q!tC7J!tC0_!tC<!,[z/B6!#Q}5!&,2$B7f1fiQ!/Iw/5\O3Q!$t]%k!$J:%>v!#6:,!$tY'!xL/2SB8!#=?,!#I#$1SB9eQB9!sr03C!sr33Q!s`3SB:!$L';4!%j<1!1K9&8c!0j3$B;!%jJ&B<!sS&6f!s/&!s85!s/+9u!s8,:q!#3u,!}I$=!#~r1!/I7,?`f3Q8FO4O4SB>!#b[B!$P~98i!$Q@W!%hT%!$f<+!$QmEeQ5[O3SB?!%/_/SB@O7O7SBA!$SCB!/CS98iO6SBB!$TmC!$$QO8!%2s,O!-Mo&BC!t3D!u}?!uo&!-M?$BO2SBD!uz+E!t$Dx!tJ`!wv%!t?-F!suC!&n,f!y+FBD!-Mx$BG!v;$!-Mx'BH!$+@B!-M5<!-LG<:9!&m\n!-La$!'0r,!ueE=;!%1A$BIQ5YQ!-OR'O7!tfu!}SJ!zT%!tX0!&ok&!&oo3!$[j~!$[j'2WQ85!$p$+0!-NG$BJ!/S`'<f2Q2l!/nb$SBK!#7]$LQ8lQ?u!$p]'2lO2SBMf6O2SBN!#?f$!s3%O!sJ+3B!1<x$SBPQ!1=g'8!%u',BQ!s;&;!%u'$9O2SBR!#@^+1<f9!-O;$BSO!&qP,BS!&AM$BT!&qP1BTQ!$^+$:!,VW,BUO2f@!sM4f9!'3o$BV!#;?'BV!%;]$BWQBSO2!sY1f!0@'+;!uu&X!sM'!&rd&O2!%N|E!s+;!$_PR:EQ;>Q!,L4G!$hr,1f]!,L@$Cp!,L@&!,hl,p+05]OA!z1$O!y_$!%&^,O!,i%+7_QB7!,hs2B6!-OR1OO2SBYf2fw!#?p1]O3Q!#?$%!#>O=!#=3,!#<nD!#:~D!#:bD!#9wD!#9?f!#8j~!#8j+!#8/E!+>y;!-O4<:L!#6GoJ!#8/M!#7y%H!#7yxJ!#7yTH!#7y~!#7yO!#7D'BNQBOQ!#6m$BQQ!#6J4LO2SBZ!#6J/Z!#6J%[!#6J2[Q!#685[Q!#6-&BWQBZ!#5{1[!#5{&BX!sC'!#5q~!#5q<OQ;KQ!,N@R1f^!,NB$Dp!,NG;!#5qB^Q7MQBY!,f-2B6!-Q_1QO2SB\f3fz!#5q1^!#5q~!#5q~!#5q~!#5q~!#5q7!-Q|;!-QA<:V!#4?oT!#5qTR!#5qxT!#5qTR!#5q~!#5qyIO2SB!,D4/B]!#5q%!,D42B^!#5q6^!#5q/]!#5q1^!#5q-]!#5q~!#5qAYQ;VQ!,PRR1f_!,PT$Ep!,PY;!#5qB_Q7JQB\!#5q-Lf`QB6!-G2%4p+01U!#5e1_!#5e~!#5e~!#5e~!#5e~!#5e7!,vJU:!,D'o!,vd$!#5ePb!#5exd!#5eT!%K{'B_!#5h~!#5hq68O2SB`!#5h/`!#5h%a!#5h2a!#5h6a!#5h/`!#5h1a!#5h-`!#5h~!#5hAiQ;aQ!,R[R1f`!,R]$Fp!,Rb;!#5hB`!-IB4MfaQB6!#zQ-!tJ'!-V&$X!#5v1`!#5v~!#5v~!#5v~!#5v~!#5v6!-JJ<!-Ig<:!+:<o!-J%$!#5vO!%uq,!tXu!#5v+B@!#5I~!#5Ikf9!#5>,f9!#5=%b!#5=2b!#5=6b!#5=,f9!#5<1b!#5<+!sB&!#5;~!#5;<oQ;lQ!,T7R1fa!,T9$Gp!,T>;!#5;Ba!#4{6!#5I-NfbQB6!-Kf%6p!+;q/!#xuEA!/F',Bc!sE&!2C:-B;!sC&d!#x{&!sL4Bd!&dk+!#xl-e!#65N!#5ke!|h@!-J'$!#sj,f!#6b~!#6b&!taAh!ta2!0<jD!-Jo`!#tu%!#z{+h!#7BB!+pk<!-I><:}!#5hRT!vFB!%P#-fQ=:O3!#tV%iQ!-IG0!tGR?r!#EWGy!#T>H!#7/ji3A4__p4pB013A!~'?85!0:t+BjQ!/Cr$3Zf5O2SBk!#7V%1oQ6!%f-$BlQ!/CO':!/CO+Bm!#F9/8!+ra$B!+@M/Bn!#7z%o!#7z2oQ:DO!#ra&:D!-JY$BpQBn!#7q+f?!#8,$!s;1!tY-lO2SBq!sE'!#81a!#8'OpB113A!'fd$1<Q6<!u^&r!$0\2Br!+$E$!#FkB!#EQ5!#Fi%8!#Fn5!#Fi0!#8D'b!-K>4OfcQB6!-K>07p+01\!y8?!#7&~!#7&7!#6U~!#6U+!#6$f!#5SE!#TgU;:!#5Sq!#5:%!#T=+SBs!#5=T!#SAC!#Dtk!#4cC!#4W$!#4M'!#4C$!#4248O2SBt!#42/t!}R&u!#422u!#42'BpQBt!#4#6t!#4#2Bq!s;'!#3u~!#3uB!#GQ&!$>G3Bv!#3u%!#EMA!#3u5!#EK%9!#EP5!#EK0!#3u'c!-MT1!,rh0B6!$l6%Of8fq!#SH1c!#SH~!#SH~!#SH~!#SH~!#SH6!-Ml<!-L~<;F!#Qnn!-M@$!#SHO!-O{'!#SHp!-Ox%!#b@N!tX0!#q#~!#q#n\O2SBw!#5v/w!+%h$Bx!#5v2x!#S~6x!#b=/wO!#T#0x!#b=-wO!#T$~!#T$?;IQ<:Q!,[GR1fd!,[I$Jp!,[N;!#T$==Q!,tu$!#5L$!,tu2B6!${9%Qf9ft!#5f1d!#5f~!#5f~!#5f~!#5f~!#5f7!+6b;!-O,<;Q!#44oO!#5fTM!#5fxO!#5fTM!#5f~!#5fyZO2SBy!#5f/y!#5f%z!#5f2z!#5f6z!#5f/y!#5f1z!#5f-y!#5f~!#5fATQ<DQ!,]aR1fe!,]c$Kp!,]h;!#5fBe!#5L&!,w&2B6!%2<%Sf:!$EB3e!#5f~!#5f~!#5f~!#5f~!#5f7!-Qo;!-Q4<;\!#44oZ!#5fTX!#5fxZ!#5fTX!#5f~!#5fyWO2SB{!#5f/{!#5f%|!#5f2|!#5f6|!#5f/{!#5f1|!#5f-{!#5f~!#5fA_Q<OQ!,_eR1ff!,_g$Lp!,_l;!#5fBf!#5L&!,y-2B6!%A?%Uf;!$E73f!#5f~!#5f~!#5f~!#5f~!#5f7!-Sv;!-S;<;g!#44oe!#5fTc!#5fxe!#5fTc!#5f~!#5fyUO2SB}!#5f/}!#5f%~!#5f2~!#5f6~!#5f/}!#5f1~!#5f-}!#5f~!#5fAjQ<UQ!,b]R1fg!,b_$Mp!,bd;!#5fBg!#5L&!,{H2B6!%PB%Wf<f}!#5f1g!#5f~!#5f~!#5f~!#5f~!#5f7!-U};!-UB<;r!#44op!#5fTn!#5fxp!#5fTn!#5f~!#5fyRO2SC0!#5f-C0!#5f$C1!#5f1C1!#5f5C1!#5f-C0!#5f0C1!#5f,!sC&!#5f~!#5f<uQ<\Q!,dmR1fh!,do$Np!,dt;!#5fBh!#5L&!,}L2B6!-KT%Yf=!%T3$!#5i0h!#5i~!#5i~!#5i~!#5i~!#5i7!-X5;!-WR<;{!#47oy!#5iTw!#5ixy!#5iTw!#5i~!#5iyOO2SC2!#5i/!'OB$SC3!#5i23!#5i63!#5i/2!#5i13!#5i-2!#5i~!#5iA~Q<gQ!,ftR1fi!,fv$Op!,f{;!#5iBi!#5O&!-$G2B6!-M[%]f>p+01H!#5i1i!#5i~!#5i~!#5i~!#5i~!#5i6!-ZB<!-Y_<<5!#47n!-Yy$!#5iO!-\Q'!#5ip<3!#5iS!tX0!#5i~!#5inGO2SC!,P8/C!,P8%C!,P82C5!#5i65!#5i/4!#5i15!#5i-4!#5i~!#5i@<8Q<sQ!,hxR1fj!,hz$!0_E+!,i#3!#5iBj!#5O&!-&Z2B6!-Ox%_!-hh$K!#5i1j!#5i~!#5i~!#5i~!#5i~!#5i7!-\_;!-[|<<?!#47o=!#5iS!-^n'!#5iq=!#5iS!tX0!#5i~!#5im4tO2SC!-js/C!-js%C!-js2C7!#5i67!#5i/6!#5i17!#5i-6!#5i~!#5iABQ<|Q!,kGR1fk!,kI$!0aJ+!,kN3!#5iBk!#5O&!-+a2B6!-R#%a!-jo$N!#5i1k!#5i~!#5i~!#5i~!#5i~!#5i7!-^f;!-^'<<J!#47oH!#DTTF!#5ixH!#DTTF!#DT~!#DTyCO2SC8!#5i/8!#5i%9!#5i29!#5i69!#5i/8!#5i19!#5i-8!#5i~!#5iAMQ=8Q!,mKR1fl!,mM$!0cO+!,mR3!#5iBl!#5O&!--e2B6!-;f%i!-m4$!%7#2l!#5i~!#5i~!#5i~!#5i~!#5i7!-HM;!-Gj<<b!#47o`!#5iT^!#5ix`!#5iT^!#5i~!#5iy=O2SC!3yk-QC:!#5i%;!#5i2;!#5i6;!#5i/:!#5i1;!#5i-:!#5i~!#5iAeQ=@Q!,oSR1fm!,oU$!0e_+!,oZ3!#5iBm!#5O&!-142B6!-=j%k!-o;$!%6r2m!#5i~!#5i~!#5i~!#5i~!#5i7!-JQ;!-In<<n!#47ol!#5iTj!#5ixl!#5iTj!#5i~!#5ix6YO2SC!4/j-QC<!#5i%=!#5i2=!#5i6=!#5i/<!#5i1=!#5i-<!#5i~!#5iAqQ=KQ!,qWR1fn!,qY$!0gi+!,q^3!#5iBn!#5O&!-352B6!-@9%m!-r6$\!#5i1n!#5i~!#5i~!#5i~!#5i~!#5i7!%E];!-L3<<x!#47ov!#5iS!-N}'!#5iqv!#5iS!tX0!#5i~!#5ihBb!#5_-Bb!#5_%!-572C>!#5_6>!$Dy/b!#5_1>!$Dy-b!#5_~!#5_AzQ=VQ!,sXR1fo!,sZ$!0jY+!,s_3!#5_Bo!#5E&!-512B6!-NX-Dp+01a!#5b1o!#5b~!#5b~!#5b~!#5b~!#5b6!-Nu<!-N:<=3!#40n!-NT$!#DMP~!#5bw!-Q4%!#DMO~!#DM~!#DMyMO2SC?!#DM/!+x3$SC@!#5l2@!#5l6@!#DM/?!#5l1@!#DM-?!#5l~!#5l@!-QK1]!'X]'=!07n&!s9%SC!+X;,]p+03^O!,i5=[!,i5'\!#6iMpfup!1-0/!#EE,p+060!#6iCp!-Q\9]fqQB6!-Dw%Ep+01e!#6g060!#6g~!#6g~!#6g~!#6g~!#6g7!-E<;!-DY<=!%7`o=!%7`T!-GK'!#6gq!%7`T!tX0!#6g~!#6gnDO2SC!1p5/CB!#6g%!1p52CC!#6g6C!#6g/B!#6g1C!#6g-B!#6g~!#6gA!-Gj0^!#6g'CAQ=m!#68+^p+03_!#6Z>\!#6Z']!#6ZMqfvp!&H,/!#F@,p+061!#6ZCq!-Gn4^frQB6!-Gn%Fp+01h!#6U11!#6U~!#6U~!#6U~!#6U~!#6U7!%8O;!-GP<=!%8Oo=!%8OT=!%8Ox=!%8OT=!%8O~!%8Oy6>O2SCD!#6U/D!#6U%E!#6U2E!#6U6E!#6U/D!#6U1E!#6U-D!#6U~!#6UATQ=oQ!-<?&!#5eLrfwp!&Gy/!#E<,p+062!#5eCr!4bb'!-Ip0_f!&wI'!&wR?B4!%rw%CFO3SCGQB6!'A+$!&qS$_fs!&qS7a!&qS/v!-JB;GfFO4!{W$Zf0QCGO2Q=[QB6QCGf1Q=Y!-?=+CGO3SCHQ1lQ=\!&ti$!s:&I!s:&!vk,2l!sA&J!x]$SCKO2Q=^Q!-J>$!-Ib$!-I@$!-Hv'!-Hd'3Q!y=$!-HNL!2ubO!-E8\Q!-D,3`!#Lt+n!#Lt%!s9'!#<s&`p+03a!'~P5CL!#=b,!'~P$CMp+03_!zR7fx!-Cu<CF!-Cu$CHeQ=YQCIQCKg04b8SCN!~4&4!%kL%!~?%!&yl$2SCOQ!-Nu%CP!wK&1!-Nu-!sY'COQ!-Nc%CQ!sN-O!sN6!-Nc%CR!sN-X!sN7N!xR$2!-N`4!sK/!xw/SCSO2SCTO2QCNQCQQCTQ=^QCRQCS!y7p5!#8{U5i!#:US9}!#8{'!zO[!um3!-La&f1Q!,X`$HO2SCU!xf+CU!xf&V!sF%!2H6$!#7',!#6S6!#6G%f0QCLQ!z`6O!z`6O3!zd%CP!#30,!zd'I!zd%JQ4AQ!z_/!sz+!t~%3Q!z[+W!z[7!sU6!zb&X!zb7!sU5!zi'Y!zi7!sU6!+<\$CZ!zs7!sU6!zz$SC[!z}$SC\O2SC]O2SC^!{$&XQC^!s/$YQC]!s/$ZQC\!{:$[Q8k!xK0!'~%9!'|p%!'~967z!3s1:!3s=1C_!|&C!{w;!|X:!%r~+80O8!-V]$C`!|mf!3bT,!sS@!'hH'[O3SCaQ5YQCa!|{W!|u7!3pM&f1!,p}'<f!5IX%CbQCb!|_>!|YAfx!41B'!&2''!|S$W!#<I4!|Z'J!-U7$!'WU&CHQ=qQB5QCGO!-U6&B6!s4$ef0O!55F$!-U0'!'4#%!'8K/CG!'5j%UfsO2fG!tF0fL!-TM-!s?-O4fH!+t%96C!-TM-!'f46fI!}]-!-U%$E!-T[,!sB/O4fJ!-U%+G!sL+w!6qO'!-T|$dfxQB6p+06I!'[Q$=wQ!#Ei'=u!#9Z-!5b\$SCc!sG0!~-52nO2SCdO2SCe!#@a%f!#@$&!#HN2!&7N'=xO3SCg!}mH8H!}[0!1\P0Ch!#:_C!'/-87}O6SC!-EcD!~AP!3>=HsO7SCj!1\B&Ck!tRD!~3@!5R>$!5O}'Cl!suC!3j,D!#3LFa!1[K5C!&%Z+!-W=~!-W=&BjQ8!zV$3Zf3O2SCn!+rP%!'$a$}O2f4O2SCoQ!-Vxr!-C|7!#MQ,!#Es'v!-Mo4!,I}&=YQCcQCfg04[c!#[7-7!'=-+oQ>vg04]GSCp!}#&Z!~V,O2SCqO2O1SCreQCr!sY&3C!}J$QCq!#J?g!#:4U!'5U$=y!#:4H^!y[2!-+=-!tc:!}nE8t!{mN!#XTWz!#Z-T!&=N+!|%Z!#F]9!xf%BJ!xf%!{w%0O2SCtO2!|4&:<!#7j,<f4!#G%%u!#G%+u!,>K$!5s{1!|7I!#=V+!,Q~8!#V5,x!,S\$`O!'aj$!#Ut3!{~$e!,;j$ZU!{~:!'E:&B8Q!|#/!#::+SCvO2!|%%weQCw!s\,CdQ!sB%!#Du?!#D&D!yJ:8h!ydX!#Bk$!y7+SCxQCs!#^m$!{+B!'C+9hO6!|SD`!{gf!#EQ+Cx!{='!#Du_2WQ84!xM&!4+#$l!zT&QC!&5u$8w!&E;+CyQ!1i@$1lQ8mf5!zx'f5!#SJ%oQ=u!3|'/!#Ef$z!{N?!#Er:!{B7!{8%!3XI,!{31!#EZ'!-f}'B6!-f}$Q>3Q>4!s5%!-fk$xO1Q!-ff,efyQB6fMp+06E!#;D5!#At,!#A;D!#6/D!#?mD!#?@f!#>`,!-f9}!#5I$!#>M$CoQ!-f#i!--}7!#>36w!-C5<!-dqE!#Z1O!-cx]C{Q>>Q!-D$-Q=YQ>A!#Ie+>@Q6IO2SC|Q!#J1$!-bC%C}!sJ0!#6u/!1sJ$Q!sQ'D0!#J1$D1!#c3q!-aG\Q>CQ!-3m'=YQC}QD1!#E78!#Kx'7fQ7gO3SD2!#Kx2!#K~/2Q6iO4SD3!#L0'8L!,M&/D4O4SD5!}de!4+SD!#I\b!5gB$!1K1'D6!sua!#JS$X!'Q4$D7!#Cy0D8!#:$C!&K[G!-gX,O!#sX~!#sX0!3l`$8mQ!2u>/D9!#KS+4!'Lj$5O2SD:Q=}Q2Wf!-|8%Q!1p|$HO2SD;!#bc$D<Q=~O!#raF!#4d<!#rI8C|!#4sCO!#4};!,rW6=YQ!~@$!v:9!#U63!|#-:r!#Tw1D=!#TwY!z6Af!,JE0D>O6SD?!{2D!#ULOD>!sv+!#U,+D@!|?gf!#`:$DA!}D2!$&}C5!-Z9C!}'E8P!trA!td%!}'m!|}FCyQ!2,}$Czf4O2SDC!-[7%2Wf;Q1oQ60!|Ke!|E4~!,{vK!|;']!#>:,!/+:-!#D:&!-ra$B6O3SDDeQDD!#<k$I!#<G,H!#<k$DE!#<k%!-rE%DF!sJ0!#<k-DG!#<k%!sQ'H!#<k%I!#<kr!-q;[Q>M!#<k/DFQDI!#6X;!#<],!#;{~!#;{N!#;ND!#:kj!-uL,!#:k~!#:k4!#:X$!#:G0D!,>3%>FO2SDJ!#:<wDE!#:<uH!#:<F!#9rD!#9%D!#8>D!#7[~!#7[R!ysm!#7[K!#7Q6!y`d!yZ4G!#7Qs!-}V$!#7Q$KeQDK!#7Q$R!#7,,Q!#7Q%L!#7Q&!-}:$DM!sJ0!#7Q/N!#7Q&!sQ&O!#7Q%P!#7Qr!-{}[Q>W!#7Q0MQDP!#7Q~!#7Q~!#7Q~!/$6/!#7Q~!#7QQOO2SDQ!#7QxL!#7QuO!#7Q~!#7Q~!#7Q~!yso!#7Q`Q!#7QrN!#7QtPQ4H!#7Q%ReQDR!#7Q$]!#7,,\!#7Q%S!#7Q&!//t$DT!sJ0!#7Q/U!#7Q&!sQ&V!#7Q%W!#7Qr!/-b[Q>a!#7Q0TQDW!#7Q~!#7Q~!#7Q~!/2s/!#7Q~!#7QQYO2SDX!#7QxS!#7QuV!#7Q~!#7Q~!#7Q~!yso!#7Q`X!#7QrU!#7QtZQ>!+F:$SDYeQDY!/:}-yO2Q!-U91B6fNp!/:x9!#u`~!#u`~!#u`&!/:xkDZ!v<6!#uc1!/:xgD[!$'q:!#uf6x!-XW@!#t7$!-X,5!#=$+y!#=L%\!#=L%!/''%D!#=p-y!#=L0^!#=L%!sQ'_!#=L%`!#=Lr!/&Y[Q>~Q?!#6T-]QD`!#=L~!#=L~!#=LCBs!#<^~!#<^K?4!#<Tx\!{uDO!|#<!{z$2!|#%!x~/_!#<T~!#<T~!#<T~!'Di/!#<T~!#<TB!y`d!yZ4^!yZ/!#<T@!yP&^!#6Q,!#<T6!/5T$!#<T$aeQDaeO9Q?>Q!-f],!-e=+B6fOp+03XQDZQ!#80$!-\:6!#806y!-d=@!#80%!-ck,!#7%o!/I&\Q>kQ!-dm-!#3T8!$+2$>mQ>nO!4u[86hf5!,ZR$1QD!-EqE!$'g~!$'gI!+[Y%!#yI+!${NC!/F}a!$'{%!/F}3!/FPr!#8`A1oQ:=!$&i$cQ!/FE$;!/F>$DdQ!/F3r!|RN!$Fc,y!-kOL?!#x\,?E!#A\%e!#A\%!t&+!#A8$f!sQ0!#Ac/g!#Ac%!sX2h!#Aj%i!#Ajq!-jY\Q?HQ!-i5'=YQDfQDi!#Aj~!#Aj~!#AjC!#X8_!'ww,!#BX~!#BXJf5!#BWxe!|pDO!#:N;!-gF6=YQ!{^$!#BW~!#BW~!#BW}!$<_,j!#BZ~!#BZC!ybd!y\4g!-m|K!yR'_!#@z,!$1X7!#8#'!#ha'keQDk!#7]$O!#72,M!$jT-?L!#6y$l!sG0!#7S,!#7P%!sN'm!#7I%n!$jQ:!#5]~!#5]]b!#?2f!+n='D!#@%+!-uw~!-uw4!#5D'cQ1oQ=|!#??$pQ!-u`~!#?2`!#5@0lQDn!#=qo!$[PV!-{/$!$d9O?P!#:{,!#?1X!um3!/]M3?KO2SDq!$c]$!%'s&CVQDqO!$z$<I!x&/!/1;E!%'a&!wT$mQ4!&vz16:!%HL4!wp=!,#Z3=f!,~:1Dr!x:D!x/9D>!xIX!#K+%!5<x'DjO7O7SDs!#3#C!$H2|8r!,~c&Dt!#<KM!{@]!5?o,!#<SD!{@0!#4uW!{F:2WQ8!$i>$oQBJ!%&B&Cb!6tb%2SDu!$lZ2!{p%4!{p&v!{p$f5!s_%BMQDvO!$lY_wQ!-gL&!|%7!0?z$!-g0%!$l\;!#<a-!/'Y$!#<Z$weQDweO>Q?UQ!/'B7B6!-w9;fP!'%<$=YQ?Z!#<v,X!#=?-!/%h,O2SDx!sN0!#=F4!/&?-DyO2SDz!#=P%{O2Q!/&F$!/&3M!5b=D!#=<,!/#+nQ?eQ!-{^&!wS4=YQDxQD{Q!5[_/6;!$z/0!v&/!v<$N!$z1/D|O2O1SD}eQD!0U-&3C!s[0D|!#QG4!vF\!~5V!,58+g!%$Q1!s^A!5c{%!%Qp&SD~!$zIg!#BnN!#4tW!0xV-eQ=:O3SE0!uhH!s[%E0Q<i!vH2!#55[!zY6SE1!x}9!#4u&f2!$_$$!5`9&<f0f1O2f2O2SE2O2Q!5Lq$8UQ!-wi/E3QBO!sk,4!-w\-5!~V$E4QD!%SM%D<f4!#5fU!#Cy5SE5f0!-l_-!#5u5!/->6f!0+;$!-la%!#eX&!}\8zQ4AQ!5eO/!}\/!${e,!}b6!#\#,E!57&$1SE7eQE7!sc,DyQ!sB%!w^6!#@DC:r!01uP!#R3:!,@z;B@QD~!${dF!%beD!%BaQ!~',!$`x'!t0Dx!}sg!%^l'B@!}0b!}&+8!xJ6!,7t'BKQE2O!|i$!#M:&!yj%E4f!3ZJ%60!|?^!|9+9!|9<!|/D:!#?:E!#>b+?W!$|[%;Q!/6o:B6!/6o=Qp!/6o&?o!#>k,m!#?;/!/6L+O2SE:!sN0!#?;5!/6{,E;O2SE<!#?;$E=!#Ue=!#Uh0!}44!s+/?p!/B=/!/6t-!,KR&!#VNd!%@qv!/5oL!#pUa!#=i$!+Qi'!sr`!+QD%e!sr3!/4X~!/4X=nQ!#;F$!/41$6O2QDdQ!/3U~!#J/7!#X,7!/2U5!#JK,p!/2U4=YQE:QE=g04L[!#;<-<!#Er2g!|s1H!#Er/E>!#;4$?eQE?!#Er,!s[-E>O2QE1QE5f0Q@=Q!-xn&!#=Z7!u>6!/4o%Cp+05e!#=Z>!~J$g06\9!uF:!#=\-!uL5!#=\-@!#=\&AeQEA!sc,E;Q!sB%QE8QE9!uG<!u=D!#6hG!/78-!#6h'!/6d4B6!/6d-Rp!/6d&?!%,+,?{!%PX/!#R>$EB!sG0!#6M4!sN'C!#6C%D!#e&~!#e&~!#e&:!#dU,!/5X~!/5X4!#dU,DpQ!/57~!#>C1!#dK@!#>K,p!/574=YQEBQED!#_\B!#dN~VQ11Q!/:a$!#dNP~!#dN~!#dN$21O2SEE!/:\$!#dN,EE!#dNN!#LT?!wf$!#dQ-!}R$!#dQ1=!#dQN!#d/D!#bzf!#b7~!y%-!#b7P~!#b7y!#an<!y8%F!y8$!#an,EF!#an_@aQ!-v`5!#an,~p+01Dp+05f!#anG!/@P$!#9i&!/@88B6!/@8-Sp!/@8&@7!#9K+@5!#IB/!6s-$EG!sG0!#I;5!sN&!%&K%EI!#9l~!#9l~!#9lF:!#9l~!#9lA!/>[w!#AG7!#9l@!#AO,p!/=U4=YQEGQEI!#9l~!#9lH9!#9lS@8!#9l~!#9l$1|O2SEJ!/D$$!#9l-J!#9lM!#Hf@!wf$!#9l/H!#9l4>!#9l~!#9l~!#9l^9!#9lS!y%0!#9l~!#9l+!y8%K!y8$!#9l-K!#9l_!&2|-l!&2|'@!3]%&l!&2|1lp+03m!&I;>j!&I;'k!#:f8p!/Ia&Ep+05g!#:iG!/Ik$!#:i'?g06][!6z@%2!-[N'!6xn&!&:P$,2CX!7U=$!/ny%p,5ADLERp,4HKRL!s,%XQ@@Q9!/z4$g06_QSEL!-LJ%@f~O3SEMp+06j!8[Y$!/I&%g06aA!tH$!sQ%!/IA-f~p+03gf}flfkfjfifhO=!/&M%@ZQ7!/&Y'GQ7wQ7xQ@df|O6Q@eQ@fO6Q@hQ@jQ@!%]10!}/3!6v9D!6s?,!#riWb!/#~1!sSE7e!#5|V!{m786!{a$9!s5$!yf%!s4-!/Ht&!#5l;!#B1@p+01D!6qQ'!w^&!u=$!-@x$0p+06k!//Q'EN!/31'6jQEN!6oI'6jO2Q@WfxO6Q@XQ!/BJ,@I!/B=<@PfzO6Q@QQ@RO6Q!/6='!/6,01`QELQ@J!#[B&1@O3!/4m,EO!/6A-EO!/0~&`QEMO1O2Q!/69%@pQ!/5v,4h!sK$!-d{&BO!-iR0B!&$a'!s<1!u8,2G!sC5!&&>6!sJ3!w@'f0!sB&!-i>+!&Xl&!-Z1,B!+tR2!sC2!,%f%!s<1!#\j,=!s`1=!s`,!&FS%!sv2A!sv,!sR-!&Uf%!s<2I!u9'!sg/!8&;81B!&f//O2!s$1!u~$K!u~1!-kf2B!-kf>!sw3!y1%Q!-ny2!-nf$!-nL$!-n'>lO4SEP!sL$;!wX3A!wX2SEQ!sF3!w[%SER!s?2!w^8SE!-gv2!wa&SET!t#3!wd%SE!-gr2!wg&SE!-gp26I!uC&W!sq3!wn0SEX!s\0!wq-SEYO2SEZO2SE[O2SE\O2SE]O2SE^O2SE_O2SE`O2SEaQA?O2SEbO2SEcO2SEdO2SEeO2SEfO2SEg!-oO%7QEf!-p9%8QEe!-p9%9QEd!-p9$EPQEc!-p9%;QEb!-o{$!t-$!s/$QQE`!&2v$ERQE_!-gI$ESQE^!-gI$ETQE]f=!s1$UQE\f!#Ce$VQE[f>!s1$WQEZfg!s1$XQEYfdf?O4!s$1Q!-q/@EgO2e!s91!yvM4h!su%!ys+!yY%!yF%!x}%!xj%!xW%!xD7!si$EZ!|U2A?!s71e!-F^,!-F7-}O4SEhO6Q!-s'%!-rn$!-rY$!-rD81!zO$i!sA3Bf~O4SEjQA!x_$kO2SElO2SEmO2f@!t%$IQEmfA!s1$JQEl!-mv$EiQEkff!s1$jQAcf!tU%MQAb!-n4%NQAa!-n4%OQA`!-n4%PQA_!1f_$!-m`$!~A$!-m`$!-nJ$SQA\!-nJ%TQA[!-nJ%UQAZ!-nJ%VQAY!-n4%WQAXfKfR!xi3!s$3!uk3!7i3%QAgQAiQAjQ@vQ@NQ@sQ1QQ@AO1Q@Ug06c6!s3%AmQAnQAoQAqQAsQAuQAwQAxQAyQAzQA{QA}p!#B>%GSEnO!-m35<QAhQ!sA9>Q2V!sA:AQAk!sA:BQAl!sA:DQ2i!sA:EQ2p!sA:HQ2g!sA/!#3p+!,yy+QA!sd&!-n6>QAr!sK1!t3-PQAt!tN:SQAv!sA:VQ2X!sA:XQ2[!sA:[Q2`!sA:]Q2Z!sA'!u:/!-LE/QA|!u>'!-mbREM!sw$!-mb'!#@@/!&Cu+p+01Bg06dVQ4pg06e3!~I'B1O3!/'T'<!~b-!~R$!sh1AQ!:;O,eO!-my$]!s+$^!s+$_!s+$!-nR%!s+$a!s+$!-n8%!s+$d!s+$e!s+$!8US$g!sD-!8Lk$!%xQ$!-n`$l!s+$m!s+$!-og$q!s+$r!s+$!-p-$!8Uz$u!s+$v!s+$!-nw$x!s+$y!s+$z!s+${!s+$!6Oh$}pB213!-iw$1!s+$!-gH$3p!-k=S!-Ry$Z!-Ry$Y!-k:2B3HAG!t/$!-qk$gi3C4Hws!tI%Ci3D3H!-qg$3!#Ii$j!t08!-l=6E2H6!s_$Ei3F2H!-kS$F!s+$!-kl$6i3G3H1!uV%!tS%!sK%9!-k<~!s+f12Vi3H6wnext!-kK$Hi3I6whave!s6%I!s+$?!s+$@O}!7Qn=\Q7t!7P[$Z!v_3J4WIN!-q7$Ji3K3Hfo!sw$!#b6$`!xs'0!xs%1!xs,i3L1H!sQ$Li3M2!s]&M!sW7!90'$i3N1!{]$3N!sQ$!#EO$!z[%y!s2$!zm%!1}'$!{#%!6Tn$!{9%v!s2$!{K%u!s2$!{]%t!st$!xO%!-o;$!yn%!vc%!|/%s!s2$!|A%r!s2$!|S%q!s2$!-xM$p!s2$o!s2$!uC$!|}&n!s2$!}7%mO4Q7`e!u6-l!v@?O4SA!-u4%OO@Q1<Q6}Q1jO2g06fUQ6}O1O6!-j|$!8L_%!7>L&1dO6OBO=O=!sE1!7?_%1e!s^32s!s?%cO6OB!8GX5!8PU&!sU%!77g$l!x{1!uF$k!s+$~!s+$j!s+$!6WW$}!s+$h!s+$|!s+${!s+$zO4Q6Rei3P4C!-wp&P!s+$D!tT>cp+04b!tT%a!tT3!~r%Q4TW!-yp$3Q!sp>ap+04`O2SEop+04_!ss1!s_52NQ!sP7SEpeQ!s&&i3R3PR!#5\$Ri3S3PR!#5o$Si3T3PR!y{%TO4Q4e!vS%6i3U3F6!,YF$U!u&$Ui3V3F6!sl%V!s9$Vi3W3F6!sr%W!s9$Wi3X3F6!sx%X!s9$Xi3Y3F6!z|$3Y!s9$Yi3Z3F59!s9$Z!s9$Zi3[3F58!s9$[!s9$[i3\3F56!s9$\i3]3F57!s3$]!sF$!s+%\i3^3F5!ty%^i3_3F55!s3$_!sF$!s+%^i3`3F5!ty%`i3a3F5!uA%a!sF$!s+%`i3b3F5!ty%bi3c3F5!uA%c!sF$!s+%bi3d3F4!ty%di3e3F4!uA%!xZ%!s+%di3f3F4!u4%fi3g3F4!u4%g!sF$!s+%fi3h3F4!u4%hi3i3F4!u4%i!sF$!s+%hi3j3F4!u4%ji3k3F4!u4%k!sF$!s+%ji3l3F4!u4%li3m3F4!u4%!~J$!s+&li3n3F3!u4%ni3o3F3!u4%o!sF$!s+%ni3p3F3!u#%p!s9$pi3q3F3!tl%qi3r3F3!uT%r!sF$!s+%qi3s3F3!uG%s!s9$si3t3F!#<t%t!s9$ti3u3F!#=5%u!s9$ui3v3F!#5G%v!s9$vi3w3F!#5N$3w!s9$wi3x3F2!u#%x!s9$xi3y3F2!uG%y!s9$yi3z3F2!u4%z!s9$zi3{3F2!u#%{!s9${i3|3F2!uG%|!s9$|i3}3F2!u4%!#?5$}i3~3F2!u4%~!s9$~i403F2!u4$40pB2140O4Q4]eQ4]!|O%!#6J$!#]<$!#Bk$!&`O$!26C$!8n_$!u$$!uA%2:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Ai415wnextpB0141i425whav!tF$42i432nx!s2$3i445s!sA+4i455ndis!s_%5i464nlen!s4$6i475ncod!sR%7i482db!s2$8i492l!s2%9i4:2dc!s2$:i4;2l!s2%;i4<5extra!s5$<i4=6offse!t:%=i4>6length!s6$>i4?3r!sC&?i4@3ou!s3%@i4A4bits!s4$Ai4B4hold!s4$Bi4C4c!sP'Ci4D3ci!u5%Di4E5flag!s^%Ei4F4la!u`&Fi4G4m!uQ'G!9mnRi4H6t_modei4I6t_lasti4J7t_!t?$i4K5t_cini4L6t_couti4M6t_holdi4N6t_bitsi4O5t_!sC$P5t_reti4Q8t_!v4%i4R8t_!vP%i4S7t_!vk$i4T4t_lci4U4t_dci4V4t_lbi4W4t_dbi4X7t_!w}$i4Y6t_nleni4Z7t_!xW$i4[7t_!xq$i4\4t_nxi4]7t_!yG$i4^7t_!ya$n011210101G114H14I14J14K14L14M14N14O14P14Q14R14S14T14U14V14W14X14Y14Z14[14\14]14^p!8;\&<p!8;>/!8;9;1p!8;4&bp+01ap+01`p+01_p+01^O@i4_3CXl!x2$_pB013b!}C$!zW$3!y8$!#6~0!s8$f!s+$!#6p/!s8$!zF$!#6b0!s8$j!s+$!#6T/!s8$!tF$!#6F0!s8$!z=$!#680!s8$r!s+$!#67%!s+$!s8%!z^$3q!s8$!s+%!s8%u!s+$!#5s%!s+$!s8%w!s+$!#5e%!s+$!s8%y!s+$!#5W%!s+$!s8%{!s+$!#5I%!s+$!s8%}!s+$!#5;%!s+$!s8$!#8{%!#5,%pB2140i4`3F21!sE$`!s9$`i4a3F2!sR$4a!s9$ai4b3F19!s9$!wO$4bi4c3F18!s9$c!s9$ci4d3F17!s9$d!s9$di4e3F16!s9$!wp$4ei4f3F15!s9$f!s9$fi4g3F14!s9$!w~$4gi4h3F13!s9$h!s9$hi4i3F1!#7-$!x4$4ii4j3F1!u4%j!s9$ji4k3F1!u4%!xB$4ki4l2F!u3%l!s8$li4m2F!u2%!xN$4mi4n2F!u1%n!s8$ni4o2F!u0%!xZ$4oi4p2F!u/%!xT$4pi4q2F!u-%!xN$4qi4r2F!u,%r!s8$ri4s2F!u+%s!s8$si4t2F!u'%!xl$4ti4u2F!u&%u!s8$ui4v1F!s7$!xw$4vO4Q4?ei4w3SEP!s?$wi4x2AL!s2$!#8R$_O4i4y3CX!wW%!#Kc$!#:;;O4i4z3SI'!sS$!8iD$!|z$2a!s+$!|z$2c!s+$g!s+$!7~-$!#;:$di4{3ROM!tG${O4i4|3HP!u:%!#H0$^!s+$]!s+$!#;J%i4}3STD!sK$!#Ha$!#;W;i4~3Ls!wF%!#IF$!#;d%i503Ls!uL$!#CB$2@i513Ls!s3$51i523La!s3%2i533Ltp!s3$3i543Lg!s3%4i553Ls!s3%!v/%Ai562c!uZ$56i572l!s2%7i582rv!s2$8i592!#9`$!#FO$2Pi5:1!~}$5:i5;2R!vU$5;o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Theorem leave_s : KLEAVE cx fin MD T M0.
Proof.
  (* UNPATCHED leave entry (L_LEAVE 0x16de0): the window-size load, the six restore stores,
     then the window test: a window -> the updatewindow call (leave_dt_s); no window -> out = left or mode past
     BAD join the leave block (leave_rc_s), else the call. *)
  intros R M st rv lf cf SI RE STD SAT SOUT Hlens Hcodes HPl.
  pose proof (fp_call_widen cx M0 M HPl) as HP0. clear HPl.
  open_std STD. unfold s_regs_leave in RE. destr_conj RE. zgetl_nil. open_leave CX SI st HP0.
  fp_call_frame HP0.
  pose proof CST as CST'. unfold i_cst in CST'. icx_cbn.
  dand CST' as (C64 & C88 & Cp0 & Cp16 & Cp48 & Cp56 & Cp60 & Cp72 & Cp7144).
  zstep Rfd.                          (* lw a2,72(s0): the window size *)
  tstep1 Rfd.                         (* sd s11,0(a0): next_in *)
  tstep1 Rfd.                         (* sw s9,8(a0): avail_in *)
  tstep1 Rfd.                         (* sd s4,24(a0): next_out *)
  tstep1 Rfd.                         (* sw s3,32(a0): avail_out *)
  tstep1 Rfd.                         (* sd s8,96(s0): hold *)
  tstep1 Rfd.                         (* sw s1,104(s0): bits *)
  lazymatch goal with |- realizes _ (zcfg _ _ _ ?Mx _) _ =>
    assert (STRM : strm_at R_segs cx (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) Mx)
      by (unfold strm_at; icx_cbn; split_conj; assumption) end.
  Local Ltac to_rcU SI HAG :=
    lazymatch type of SI with sinv _ ?st _ _ =>
    lazymatch goal with |- realizes _ (zcfg _ _ ?R9 ?Mx _) _ =>
      eapply (leave_rc_s cx fin MD T M0 CX Hh OBLOW ADLER HKRL R9 [] Mx st _ _ _ SI) end end;
    first [ zreg | icx_cbn; zreg | assumption | close_std | exact HAG
          | match goal with |- ?G => idtac "RCSIDE" G end ].
  Local Ltac to_dtU SI HAG :=
    lazymatch type of SI with sinv _ ?st _ _ =>
    lazymatch goal with |- realizes _ (zcfg _ _ ?R9 ?Mx _) _ =>
      eapply (leave_dt_s R9 [] Mx st _ _ _ SI) end end;
    first [ zreg | icx_cbn; zreg | assumption | close_std | exact HAG | lazymatch goal with |- hideP _ => idtac end
          | match goal with |- ?G => idtac "DTSIDE" G end ].
  destruct (Z.eq_dec (c_w cx) 0) as [Hw0 | Hw1].
  - (* no window yet *)
    pose proof ((proj1 (proj2 (wsz_facts cx))) Hw0) as Hz.
    zbr Rfd true.                     (* beqz a2 *)
    destruct (Z.eq_dec out (c_osz cx - cout)) as [Ec|Ec].
    + zbr Rfd true.                   (* beq s7,s3: nothing written *)
      to_rcU SI HAG.
    + zbr Rfd false.                  (* beq s7,s3 *)
      pose proof SAT as SAT'. destruct SAT' as [Hmode _]. icx_cbn.
      tstep1 Rfd.                     (* lw a2,8(s0): mode *)
      zstep Rfd. zstep Rfd. zlit.     (* lui / addw a3 = BAD - 1 *)
      destruct (Z_lt_dec 16208 mode) as [Hm|Hm].
      * zbr Rfd true.                 (* bltu: mode past BAD - 1 *)
        to_rcU SI HAG.
      * zbr Rfd false.                (* bltu *)
        zstep Rfd.                    (* li a3,4 *)
        zbr Rfd true.                 (* bne a1,a3: flush is not Z_FINISH *)
        to_dtU SI HAG. unfold hideP. intros _. cbv [DONE]. icx_cbn. clear HKRL HKRX HKW.
        split.
        { destruct PR3 as [PR3 | [PR3 _]]; lia. }
        { lia. }
  - (* a window *)
    pose proof ((proj2 (proj2 (wsz_facts cx))) Hw1) as Hz. cbv [WIN_SIZE] in Hz.
    zbr Rfd false.                    (* beqz a2 *)
    to_dtU SI HAG. unfold hideP. intros E. exfalso. exact (Hw1 E).
Qed.
End Leave.
End FXG.
End S_Leave.

Module S_Inflate.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry.S_Loop S_Ret OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry S_Uw S_LeaveA S_Leave.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

Section Inflate.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet).
Hypothesis CX : ctx_ok ROMHI_S cx.
Hypothesis Hh : m_halted MD = None.
Hypothesis Hfin : forall i, 0 <= i < c_n cx -> 0 <= fin i < 256.
Hypothesis OBLOW : c_ob cx + c_osz cx <= c_u cx - FRA.
Hypothesis MEMCPY : memcpy_spec_s.
Hypothesis ADLER : adler32_spec_s.
(* [comment removed for export] *)
Hypothesis A_HEAD : arm_stmt L_HEAD HEAD.
Hypothesis A_DICTID : arm_stmt L_DICTID DICTID.
Hypothesis A_DICT : arm_stmt L_DICT DICT.
Hypothesis A_TYPE : arm_stmt L_TYPE TYPE.
Hypothesis A_TYPEDO : arm_stmt L_TYPEDO TYPEDO.
Hypothesis A_STORED : arm_stmt L_STORED STORED.
Hypothesis A_COPY_ : arm_stmt L_COPY_ COPY_.
Hypothesis A_COPY : arm_stmt L_COPY COPY.
Hypothesis A_TABLE : arm_stmt L_TABLE TABLE.
Hypothesis A_LENLENS : arm_stmt L_LENLENS LENLENS.
Hypothesis A_CODELENS : arm_stmt L_CODELENS CODELENS.
Hypothesis A_LEN_ : arm_stmt L_LEN_ LEN_.
Hypothesis A_LEN : arm_stmt L_LEN LEN.
Hypothesis A_LENEXT : arm_stmt L_LENEXT LENEXT.
Hypothesis A_DIST : arm_stmt L_DIST DIST.
Hypothesis A_DISTEXT : arm_stmt L_DISTEXT DISTEXT.
Hypothesis A_MATCH : arm_stmt L_MATCH MATCH.
Hypothesis A_LIT : arm_stmt L_LIT LIT.
Hypothesis A_CHECK : arm_stmt_ob L_CHECK CHECK.
Hypothesis A_LENGTH : arm_stmt L_LENGTH LENGTH.

(* [comment removed for export] *)
Lemma kret_of_krx : forall M0, KRX cx fin MD T M0 -> KRET cx fin MD T M0.
Proof.
  intros M0 KX R M rc m Hrc RE STD Hm Hr HP0.
  pose proof STD as STD'. dand STD' as (_ & _ & _ & _ & _ & FRM & _).
  eapply (ret_s cx R [] M MD T rc CX Hh RE FRM).
  intros R9 HB. eapply (KX R9 M rc m Hrc HB STD Hm Hr). apply fp_call_widen. exact HP0.
Qed.

Theorem inflate_s : forall Rb l M st lf cf,
  ainv cx st lf cf -> c_cin0 cx = t_cin st -> c_cout0 cx = t_cout st -> c_W0 cx = Wm cx st ->
  s_regs_entry cx Rb l -> e_mem cx fin st lf cf M ->
  KRL cx fin MD T M -> KRX cx fin MD T M -> KW cx fin MD T M ->
  realizes R_segs (zcfg R_segs L_INFLATE (zupd Rb l) M MD) T.
Proof.
  intros Rb l M st lf cf AI H1 H2 H3 RE EM HKRL HKRX HKW.
  eapply (entry_s cx fin MD T Rb l M st lf cf CX Hh Hfin AI H1 H2 H3 RE EM).
  pose proof (leave_s cx fin MD T M CX Hh OBLOW MEMCPY ADLER HKRL HKRX HKW) as HKL.
  pose proof (kret_of_krx M HKRX) as HKR.
  pose proof (kall_s cx fin MD T M CX Hh Hfin HKL HKR A_HEAD A_DICTID A_DICT A_TYPE A_TYPEDO A_STORED A_COPY_ A_COPY
                A_TABLE A_LENLENS A_CODELENS A_LEN_ A_LEN A_LENEXT A_DIST A_DISTEXT A_MATCH A_LIT OBLOW A_CHECK A_LENGTH
                (meas cx (st_load cx st) + 1)) as KA.
  open_K KA. exact KD00.
Qed.
End Inflate.
End FXG.
End S_Inflate.


Module S_U2B.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* a worker 1.4: uncompress2_z's exit is new code at 1.4: *sourceLen -= len + avail_in; *destLen -= left + avail_out;
   err kept in s0 over inflateEnd (no dest == buf case, no *destLen = total_out). inflateEnd is 1.3.1's code. *)
Definition L_EXIT : Z := 85676.    (* 0x14e4c: uncompress2_z's exit from the inflate loop *)
Definition T_ZE1 : Z := 94736.     (* 0x17168: inflateEnd, jalr zfree for the window *)
Definition T_ZE2 : Z := 94760.     (* 0x17180: inflateEnd, jalr zfree for the state *)
Definition RA2 : Z := 85728.       (* 0x14e80: uncompress2_z after jal inflateEnd *)

(* [comment removed for export] *)
End FXG.
Ltac zgen :=
  lazymatch goal with
  | |- realizes _ (zcfg _ _ (zupd _ ((_, ?e) :: _)) _ _) _ => let x' := fresh "gv" in set (x' := e); clearbody x'
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

Theorem u2_exit_s : forall Rb l M MD T (u p w rc len left m zc : Z) (gp tp s5 s6 s7 s8 s9 s10 s11 : Z),
  m_halted MD = None ->
  zget_l Rb l kSP = u -> zget_l Rb l kA0 = rc -> zget_l Rb l kS0 = u + 168 -> zget_l Rb l kS1 = u + 160 ->
  zget_l Rb l kS3 = len -> zget_l Rb l kS4 = left -> zget_l Rb l kS5 = s5 ->
  zget_l Rb l kGP = gp -> zget_l Rb l kTP = tp ->
  zget_l Rb l kS6 = s6 -> zget_l Rb l kS7 = s7 -> zget_l Rb l kS8 = s8 -> zget_l Rb l kS9 = s9 ->
  zget_l Rb l kS10 = s10 -> zget_l Rb l kS11 = s11 ->
  zc + FRA <= u -> DATA_LO + DATA_LEN <= zc -> u + 208 <= 140737488355328 -> 0 < p -> p + STATE_SIZE <= zc ->   (* [comment removed for export] *)
  0 <= w -> w + WIN_SIZE <= zc -> reach m ->
  mem_wr R_segs M (u + -1024) 1232 -> mem_wr R_segs M p STATE_SIZE ->
  mem_u64 R_segs M (u + 56) p -> mem_u64 R_segs M (u + 64) A_ZCALLOC -> mem_u64 R_segs M (u + 72) A_ZCFREE ->
  mem_u64 R_segs M (u + 80) 0 -> mem_u64 R_segs M p u -> mem_u32 R_segs M (p + 8) m -> mem_u64 R_segs M (p + 88) w ->
  (* [comment removed for export] *)
  (forall R' M', w = 0 ->
     zget R' kA4 = A_ZCFREE -> zget R' kA1 = p -> zget R' kA0 = 0 -> zget R' kS0 = u -> zget R' kSP = u + -16 ->
     zget R' kGP = gp -> zget R' kTP = tp -> zget R' kS5 = s5 ->
     zget R' kS6 = s6 -> zget R' kS7 = s7 -> zget R' kS8 = s8 -> zget R' kS9 = s9 -> zget R' kS10 = s10 -> zget R' kS11 = s11 ->
     mem_u64 R_segs M' (u + -8) RA2 -> mem_u64 R_segs M' (u + 56) p -> mem_u64 R_segs M' (u + 72) A_ZCFREE -> mem_u64 R_segs M' (u + 80) 0 ->
     mpostL R_segs M M' [(u + -16, 16); (u + 160, 8); (u + 168, 8)] ->
     realizes R_segs (zcfg R_segs T_ZE2 (zupd R' []) M' MD) T) ->
  (* [comment removed for export] *)
  (forall R' M', w <> 0 ->
     zget R' kA4 = A_ZCFREE -> zget R' kA1 = w -> zget R' kA0 = 0 -> zget R' kS0 = u -> zget R' kSP = u + -16 ->
     zget R' kGP = gp -> zget R' kTP = tp -> zget R' kS5 = s5 ->
     zget R' kS6 = s6 -> zget R' kS7 = s7 -> zget R' kS8 = s8 -> zget R' kS9 = s9 -> zget R' kS10 = s10 -> zget R' kS11 = s11 ->
     mem_u64 R_segs M' (u + -8) RA2 -> mem_u64 R_segs M' (u + 56) p -> mem_u64 R_segs M' (u + 72) A_ZCFREE -> mem_u64 R_segs M' (u + 80) 0 ->
     mpostL R_segs M M' [(u + -16, 16); (u + 160, 8); (u + 168, 8)] ->
     realizes R_segs (zcfg R_segs T_ZE1 (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs L_EXIT (zupd Rb l) M MD) T.
Proof.
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#2GGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000]S11O1g001;S12g001[S13g002;S14Q11O2S15O1S16g002`S17g06h8g06hnQ11!s%Sg007<S18g04h5S19g04:DS1:g036AS1;g00<nS1<Q!s%1g00>8S1=O1O1S1>O1S1?O1S1@O1S1AO1S1B!sA%CO1g06jLfBO1g02feS1DQ1CO1O3Q18!tO&VS1EfFfEg0097S1FO3fA!sF'Q1EfGfFg00C7S1GO3f?!sA/HfGg00GIS1HO3g00:US1IfCg00EMS1J!u#/=SS1K!s4$!s+%!u3&LO1S1MO1S1NO1!s$%S1OO2!t4/IfHg02<GO3Q1IfDQ!t#-!s%$!se$P!sa%QO1S1RO1S1S!sk1JfIg02=e!uT3KfJg02?C!s>3LfKg02@aS1TO3f=!sA/MfLg00>]S1UO3f@!sA/NfMg00AYS1V!sA3OfNg00JES1W!ve3PfOg00KcS1X!sA3QfPg02B?S1Y!sA3RfQg02C]S1Z!sA3SfRg02E;S1[!sA3TfSg02FZS1\!sA%g01MgS1]Q1IfIg06KLO2fPO2Q!s9$g06kCg06ljO2fJ!s<'fR!wK4!xJ+!xG&^O1S1_O1S1`!xE'aO1S1bO2!sb4!s%~!s%7BO1S1cO1S1d!tg%e!z9,fO1S1g!s6'!s$;S1hO1S1i!sLCjO1S1kO2g01TJS1lg00DoS1mfR!vh+Sg00dWS1nO2fM!s<&mfS!sF+Tg02RPO2fO!sm$CWS1ofQO1g00c7S1pg00QfS1qf[Q1IfXg00<PS1rQ1eO1S1s!w46!wp+KQ!#3B$tO1S1u!u23vO4Q1pQ1qf\fXQ1nO4g02o7S1wQ1qf!tj$Z!t&1K!xn/xO1S1yO1S1zO1S1{O1S1|O2fYO4Q!si%^Q1If[!si$!wX$}O2g05iC!sG+_Q1If\!t21!tz$~O1S20O1S21O1S22!s_$jlS23!sb+`Q1If]!sb$QO1S24O2Q1m!sE+af]f^O4g032<S25Q1qfbQ1If^!sX$?O1S26!t{0cQ1If_!uf4LO1S27O1S28O1S29O1S2:O1S2;O2f^O4Q10Q11O1Q17!}9%faQ1m!#6|+3`4S2<f2g06nRO2Q23O3S2=!}e&2<f3g05n2O2fdO3S2>!s?,4Q1G!uJ%3S2?!s>,5Q1HO2S2@fg!~U+2<f6Q1FO2S2AQ1IfhQ1rQ1@O1S2BO2S2C!sP/7Q1UO2S2Dfa!s=/8Q1VO2S2E!s=19Q1TO2S2F!s=1:Q1WO2S2G!s=1;Q1XO2S2H!s=1<Q1YO2S2I!s=1=Q1ZO2S2J!s=1>Q1[O2S2K!s=1?Q1\O2S2L!s=%!w|$?Q1Ifr!ud$!xB$MO2g0700S2N!xH+@Q1IfsQ!z[$r!s<+!vF$tQ22!w[%!s='BQ1IfuQ!ye+g00YWS2OQ1qfyfCg02WgS2PQ13Q11!#>n$2Qg02XGS2R!s9%Q1IfvQ2B!}P&!wL$SO4Q2PQ2QQ!sL11SO2S2TQ26!sG;OO2!sD$g02XgS2UQ2!{U$VO3!s$$4g013bS2WQ1qg015DS2Xp,2fx!s6$71Yg018LS2YfEQ2UQ15O!u%$ZfDfyO6fxO3pB1000!s+~!s+:i202M'pB1120i212R!s2%1!|`-g02T3S2[!|h&b!{s$O1Q2=Q2>Q!{{,@fh!y?,!xG$i!wF$!s;,Dfb!s3,E!s3/F!s3/G!s3/H!s3/I!s3/J!s3/K!s3/L!s3%!zZ,sQ2MO2Q!zM3t!zM%s!zM1u!zM9v!zM,Q!zH%zfC!yD6w!z3%!z':w!z'$!z$;w!z$,Q!ys,Q!yn$Q!yi03DQ!yU$zO6fy!yU~!yUB!yO%!yI%g02Pm!wI&!#?aYjO1!s$ES2\g02LF!t3'!#;P$2]Q1}O2O3f<Q1of^O!vr$2Pg02YGS2^g02Z3S2_g02Z_S2`Q11g05f!#J=$5fZ!u+$r!st%2g02[HS2a!sC$2\1S2bg02\PS2c!}p%dO3Q!sE$Q2cO2S2eO3g02\oS2fO2Q2UQ2^!#It$2!s0$g02^9S2gQ11f!sf$hg02_5S2i!|s$g02_SS2jg02`7S2k!s;'`bS2lg02aAS2mQ2mg02aaS2ng04@\S2oQ!sQ&Q2lQ!sG$Q2ng02cIS2p!sB;mS2q!uM%dXS2r!um$=O2S2sg05:MS2tg02ebS2u!x61!#@]-<!s2-KQ1xO1S2vO1S2wO1S2!s5$y!wr'z!w},{O1S2|O2S2}O4g02fES2~O7g02bAS30!u$7Q!u?9Q!u:$Q!tr,!tl-!t@,O1S3!x;%e;S32Q2sO4Q2~O7!s|BsQ32Q!uv0K!u|3!uV'!t9/3O2!t-&S34O7O7Q1DQ2mO1Q!uRX}Q!u%034O7S35O8g02iX!s_,nO2S36g02j:f0f2g02jlS37g02kFS38g02kfS39O2S3:Q18Q!s9$lFf0f2O2Q39O3dg02m2!ud$mf1O3O4S3;i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!#RP$DUS3<!#9'%0Q2|O3g01E7S3=Q1]Q31f0O2Q1]f0Q33O2S3>O!t`$!sD$2|f1!sD%1!sD$O2!#3v,5f0f`f1O2i267__arith!tU$6!sd,_!sd%_!sd&g02V>Q1qfi!#6t5f!#7X?f!#7X?f!#7X5S3?!sG&2PQ2^Q2_Q2`!s5$!#38$b!s%$c!yL%@O2!sD'dQ2e!sf%AQ2fO2S3B!sh&!s/0!#3c&S3CO3!#3j/][S3D!sq$gQ11f2O2S3Ef1g02^W!yE$O4S3FQ!#3|%Q2j!zUTg02gGS3G!|6&!|3&bO2S3HO3!|F-kO2S3I!{v+J!{r+!tCVQ!t>&!#4@1!s%DKQ1?!w'%KO1S3L!}i3!}q,MO2!t,Xz!sy;!t#'NO2!v5&!#6h$!#:M%2S3O!v:+P!v:f3O!u6-eO1S3QO2S3RO3S3S!#3O/S3T!#4F`!t5%mO2S3UQ32Q!x{2!#Cx$S3V!t>+W!t6X!uN&V!s}'S!s}%X!yz,2\O2S3Y!#5w'!t3W!u87!#]i$S3Z!u8+[!u8_Z!t}'6O2S3\O3S3]!tD$!u0'S3^!u3nO!u3%_!t'+`!u3__Q!u$%a!u$2bg02i4!sf7O5O7!s$-8O8O8Q36Q3;!#9A$!#95$!#9+$!#8|$i274__x2!s4$7Q!#6Y%]Q1If0Q!#]_$kO2S3c!s;%Q3MQ3NO2S3d!#58$e!sS&3Q!{[%f!s=%g!#8[%1m!sC%2BO2S3hO2S3i!sA'IQ3h!yq$!yc$!sW21SO2S3jO2S3k!sW-j!x8$!z<&l!sZ3OO2S3!|'$n!sZ-m!sZ/og02HUO2!s$,!#G~95!s+$7f0f`fgfDfEfFO5!#;/$O4g02mQQ17!#KR%jf0!#:<5g!#:x?g!#:x?g!#:x7pO4i281M!ws$8Q3?O2g074o!tR$Q3pO3g04dlS3q!tj,k!tj52C!tc;h!tc@h!#M77i291X!t`$9fj!t_$6VS3rfk!sY%!}0%sg05g_S3t!ta$!ss&sO2Q1vQ3sQ1J!#`5$3uf?!tp$!#<U$!#<L&Q2h!#;~+!#:JE!}F+s!}F%v!}b0!|c%w!#4i'!|,?Q!{t/sO2S3x!s3%!uM%y!yU$!#AK$iO1!#A>%!u7d3w!u7&3uO2S3zO3S3{!u:,3v!uV'v!uV%|!uBQQ3y!t$$!s1$x!sl$S3}!uA7O9O3g05]ES3~!xv&3=Q!#b&$lQ!#Vc$6O2f0O4!}B+f0O2S40Q1lf0!xG$iO1S41O2O2S42O2i2:1v!t`$:O2Q!s~5!~'$j!s~,4!}Z$012:!#T93!#M80!#q0-!#MG-KQ!#pG$!#>U%43!s,%4!#>k/45Q2YfofnO2fmflO6fkO3f0!th0oQ1Ifl!th1!sD,pQ1If!#3r$f1!v-/1O2S46Q1lf1Q!u~'7!uB5!tP%sfrO2fqfpO6fo!tP$!t+%rQ1Ifo!t+%3!t+/4O2S48Q1lf4!t++9g078IS4:ftQ1Ifq!#6L$4;Q!}6%!s;'!}6&4;Q26fH!zu`!|p%Z!zFHS4<!zI&!|['!tm%=!z@'S4>f0fr!|^h!#>+$!|/IS4?!|2,4=!~B%4@Q!|&,S4A!th/O9O3!{$0!#]H$uQ!#eh$S!|$,!{v'2\!wh%B!{:'!{i2!sg%vQ!#f,$!sg'!sU,!yM;xfwO2fvfuO6ft!zw-!sv%!w,$u!sv1!sD,yQ2T!zp'!zf'!tv'C!t?;|f{O2fz!#dp&f0!ss&{Q1Ifx!t9%!zf&!z\'!sz'DQ3rf}Q1Ifz!}w$AO1S4EO2S4F!z_&!sC'!z_'FQ3ufQ!z_f!#8m04EO2O3S4G!#6=N!zr'!u$%H!#64,{!#8Ol4GQ3zO3S4I!z}N!zz-H!#8-$!#7{/{!zt<!#3h$~Q1If{!uN$!#6v1!#7M6p+01@Q1If|!sX7!yL:p+01Bp+01AO2!sg$f~O6f}!#6g2!sM$Q1If~!t&1!sG0CQ1I!tS%!sJ$1O4Q!#6T;p+01Fp+01E!tF%D!sg$O6!t7$!#6c+!sH$!s}&B!s}%3O4Q49Q4:p+01G!sB&D!#E@$4J!zm%!sA2!zs'JQ26!#c`$!zsb_!#4kIK!z`2!ts%L!#4j+Mf0!u{%!zfga!#6WON!z[-L!#6W%O!#6W/P!tk2!#6Z8p+01H!w2&E!uX$!#5w1!#6N6p+01I!s[&F!s[7!yM>Kp+01J!yM%!sg$H!yM%G!#6c2!sS$!t3&H!t31!sJ0L!sJ&I!sJ%!zv$C!tO>Op+01N!tO%M!sg$!tO%K!#6s+!sH$!s}&K!s}%!zv$Dg07:<S4Q!s|-p+01Rp+01Qp+01P!t0,g035^S4RQ1;!#79%S!#f[&K!#Yt6!#BF-!s82BO1S4TO1S4UO1!s$AS4Vg02H9S4Wg036_S4XQ4SQ4VO2dO3Q!t]&LO1S4YQ1JQ27O1S4ZQ4WQ4XQ4YQ4Z!sP$S4[Q4RQ4YQ2]!sC,2]!sC&\!sp'<Q1^O1S4]O1S4^Q26!sS'^!zS$!sS$_fPg07;`g07=Ng07?<f{g03=>S4`Q11!wO$!|I$!#3:&QQ3yfQO4i2;1z!yh$;fLQ1E!w2,!v5$=O1O3S4afzO6g03>YS4b!#FH5!vn'44O1S4cO1S4d!vM'!sx$Q2PQ15Q2RQ14Q11Q4]g03>9S4efPQ41O2S4fO4!tF$O3S4g!xW2!vF$!xJ>!x>5KQ1~O!x5Bh!vg'SQ4h!x'+!w{%!w4%i!w{-i!w1&j!sK,1tO1S4k!sK-k!sK&l!sK$^Q1m!ws,1m!sC&mfGg07@jg07BXg07DFf{Q!wn$!{w&M!#E4%!$?a$!|='Q!#5y%mO2S4ofHO!#4X$;!sa&!sT3f0!sI,fCQ1I!sH$mO2g03EFS4p!t8'Q1mQ1SQ3!#Y@$I!s8%!#A,$qO5O6!y+2MO3fwO6Q!}Y-!#LA-!xgB1_fGO4Q4gO3S4r!xUR!#sY:!s/%d!x\?!s$'S4s!xd-s!xd21_O1S4t!x?-t!wz&uQ!}G%4^Q4E!xB,4E!sF$f>g07F4g07Gbg07IP!x?'p!}/64Hf?!w_+:Q!|k'7K>S4v!|k9KQ!|c%w!u=,x!v}9yQ4ef>!#Ml$4Q4rO3!w&IK!v|:!|k5!s2$!#5&$y!tY%zO1S4{O!w@BO1S4|!wB-|!vX$g03fZS4}!wJ-uO1S4~!wJ-~!wJ%50Q50Q4[g07L^g07NLg07P:!w1/I!w1$!#Sx3IQ4x!#E4$!#:>$S!vU4P!#GG%efQ!#4=$5!v_%!v}8?!v}'!{B5H!s<54]Q51!#52$R!#^S%52O3!#;d$!#:p$!#;d$OO3!~/&!#<\&4fO2!si$v!|y9!x}+!uK:f0O4Q52!xr%!#<',!xrL!#6h7!yA;A!xR$53O1!s$QS54!y,,54!y,&5HES55Q4[Q4jQ50g07Qhg07SVg07UDf|g02M@S56fH!#xe$1g07W2S57!#:=;!vU+3O1S58O1S59O1S5:O1S5;!t\'p+01T!x25f0O4S5<!w&61!y=;@!y==I!y=84efR!sZ&!x?$!#c4%3!x-%!#A8,!#5~<!wwD!s8'2!uv$!$/0$5>O!wiBO1S5?!wk-?!#66%l!wf$m!zo&O!#:U$5@g07XQg07Z?g07[mf}!#:A%5@!uv$8!uf$o!s\&P!s\&A!{e+!sS4f0Q!sE-!#:G$5@O2S5BQ1I!sP$mO2Q!#:q$O!#:q+!#:^/T!|3%1MO3fyO6g0439S5C!#7=%R!u:,sO2S5DQ1vQ5@!#|j&!s%-3@!v-%E!v9,FfeQ4<Q4>!#J-$P!#J-&g044eS5G!#Jd%5@g045PS5HQ5FO1S5IO2S5J!sA$D!#cY$5KO2S5L!sW+!#K=$5MQ5KO2g0460S5!#K^$!#Ka$1f0i2<1x!v9$<!s9%!{r$46UQ1]f1f0O2O1i2=1y!sJ$=!sP%S5OQ5JQ5Mg0473S5P!sz'!s%/I!t-$!t%'!s19I!sS&!w[$g047Y!tP+8<Q1I!tP&4O2i2>1m!s]$>i2?1n!s1$?S5QQ5@!s%$BQ5IQ!vS$8`g049ES5!#l7'1Q5HQ5H!tT:5R!y''Hf0O1!#M9%<Q5FQ26!sA&26O2O<S5SOBQ5KQ5K!sY'KO2O<Q4?Q4A!x,2O4Q5LeO9!uY'C!#Q$'!$%JD!$$OD!#}]D!#|gD!s=;[!#RgAZg02gjS5T!#wI+O7Q3^!#v~H!s+$7S5U!v7'cQ3eQ!#v>$3=Q3kQ1lQ3j!#^{%Q3lO!#t_AS5V!wA%!~o%flfmfn!#th&g04=NS5W!y:$Hg049dS5XQ1:Q1;!$'6&5Yg04:gS5ZQ5F!z/$2O1O2S5[eQ5[!x-~!x-z`!x-B_Q!x%3b!x%Q\!x%:n!x%$m!x%+o!x%E]!x%%Jp+01Qfmfnfo!x%'Q5W!#83+!#w,%2S5^eQ5^g04Q>S5_!#6~%T!sO&Q!#8\%`Q!x:%2O2S5a!sC,OO2S5bf9f5g04ReS5cQ5`!~{$XQ5YQ5aO2O1S5dQ5bQ26f1f0g04TLS5e!t+'Q26Q1O!~w&38g04UnS5fg04VKS5g!#Lp%!tx%!#y4$S5iQ!s?&O!s?&j!tu&k!z%$6O7O8!#N9$g04BkS5l!uJ$g04DKS5mQ5`O1Q5aO3Q5bf9O4Q5UQ!{Z'Lp+01Sfofpfq!vW5R!#z|'2S5neQ5!$h],!$8;75EO2Q3AO3!$7x$5o!sM&5o!$7o,5pO3S5q!{v,D!x{$Ef!$7p&3O2O4S5r!$7a^!#zx3J!#@79{O1S5s!#?V2tO2S5u!$4{$!$4k+5v!$4k`UQ5T!$4J,5w!$8vf!$6i$!#X}%2S5xQ!$:;&!$:0+5y!t8aSQ32Q5x!su+z!#3bY!$2@T2;O2S5{O3S5!#di'!sl@5|!#4M2!vcF5|Q3\!vS&!s`,!#5&$!#5+Hi2@4__x!#DU$!#Dk$!s%%!$%B%5tO2f!wf$}Q1l!#{+&5~!sG&4!$2Y,60!s;+3QO2f5O2S61!#5{%1!$14&4!v9%62O2Q1lQ62!#65&!#CD$6!}m%!s;&!$R/?!#6K%!s+$@!~u%Tp!#dk&Sfn!~|$rO7!~|52;!~|'63eQ63Q!#6P'!sJ'T!#4Y$64!#6P%!uB$5!sC&S!u9&6!st$fbQ5cQ64!#6N+65O2O1S67Q66Q26f4f0p-0!vz,!#<B,!#33g3OQ!~R'!{R,68!}[f5xQ3R!$AQ%!~]+69!t$,!$R;:beS6:!sB7f5O6S6;!uMH!uS+{O3!$1C$6<!$#e/!{Q%!{MG!{E%i2A4__p!$Ln$A!wZ0!zx%1!{V%2O2S6!$Ln$f!{V$6>Q3<f5!zb&!$:G$!yZ,?Q1If2!yH&@!zv6!zj2!s+$Af0!su+p+01U!#:R+!zB+2;!ss$+01N!{D+UfofsO6!{;%!#<1+Q!#<+$WQ5mQ64O1Q65O3Q!za&O4!u_,!#:_,!z;E!#9/D!#8ZD!#7jD!#7=~!zu-A!sVA2s!#7#1S6B!t0Bw!#6w]!#6o25}Q5~Q60Q!#61$4D!#6K'!y{%C!#5iYVp!#cL&Ufpfqfrft!#5i,!y~&!t0$DeQ6D!#5a+Y!zE&V!{?&E!#5a%7O2S6F!sw$!sE$ffQ5cQ6E!#5V,F!#5V$G!{>%26f6!#5X^!#4xD!#4@CQ!#3xIO!#3m%H!#3m_!#3e56=Q!#3J/f3!w;&IQ!#38[W!#38+!wO$!s,%P!xc+Wfqfu!#30;YQ5mQ6EO1Q6F!#^j$!x=%!#32'!#O`~!#O`p!#B|U4O2O3S6J!#ByG6J!#ByU6J!#By<!yaG!wL'!#Pz01!$M@,4O2S6K!#A}%K!#A}1K!#A}C!$L$,p!#dS&Xftfufv!#Mh4W!$pe$!zr%LeQ6L!#3/+[!sJ&X!#3/%M!#3/%9O2S6!$$=&X!t~&OQ1mfiQ5cQ6M!#38,N!#38$PQ6OQ26f8f0Q!#Q3$X!#Q3%24!#Q3'Q5fQ5gQ5h!tb%!#Ps$2!#5~&!#Rj$!#Pp2!{[&[!{[$MO1Q6NO3Q!t\$!{W~!{W~!{WS2!{W%R!{WIR!{WWR!{W~!{W$2O2S6S!{W&S!{W2S!{WSSp+01Zfvfwfx!{W5Y!$yU%!yj$TeQ6T!{W,]!sJ&Z!{W&U!{W&;O2S6V!sC+!t~%W!#t+/!s+3<Q!#xR$S6X!s,%Y!#T~/6Zfl!|:$U!|:-V!|:%[Q6WQ26f:!|:+Z!|:'2!|:72!|:,!uN'\!|:?]!|:$UO1Q6VO3Q6WQ6Z!|:~!|:~!|:R!$z?$S6]!|:I]!|:W]!|:~If3!u:$S6^!|:&^!|:2^!|:SUp+01\fxfyfz!|:5[!t=$!yj&_eQ6_!|:,_!sJ&!z%%S6!#c%&=O2S6a!sC,!t~$b!|:4<Q!{x3cfo!{x$!#cF,6aO2O1Q6bQ26f<!{u+\!#c>&}!{u6!u$$!#b~%}!u1&d!{u?_!{u$`O1Q6aO3Q6bQ6c!{u~!{u~!{uS|!{u%e!{uIe!{uWe!{u~!{u$|O2S6f!{u&f!{u2f!{uSWp+01^fzf{f|!{u5]!t=$!yj&geQ6g!{u,!{X'^!{u&h!{u&?O2S6i!sC,!t~$j!st$fr!{V$h!{V-i!{V%jQ26f>!{V+^!{V'|!{V7|!{V,|!tj&k!{V?a!{V$hO1Q6iO3Q!t[&!{X~!{X~!{XC!$U/+!sS@4G!{BP!$TB%!{7x4EO2S6l!{7&l!{72l!$6v%!{7LYp+01`f|f}f~!{75_!t=$!$h2$6meQ6mg04VhS6n!{<&c!sO&`!{<&o!{<&AO2S6p!sC+!u'%qfQfM!{9$o!{9-p!{9%qQ3uf@!{9+`!{9&4EQ3u!{93!tc$!{9%!sF$O2S6r!{9325!{9,c!{9$oO1Q6pO3Q6qfQ!#7h~!#7h~!#7hAw!{6H3w!#7RP{!{62S6s!{9i6I!{/&I!{/2I!xE&t!{2N[p+01bf~p+01@p+01A!{85a!#8@$!t'%ueQ6uQ!{3+e!sJ&b!{3&v!{3&CO2S6w!sC+!#6A$xfefa!{3$v!{3-w!{3%xQ3ufB!{3+b!#Hm&6!{36!t^$!#Hm%6!tg&y!{3?e!{3$vO1Q6wO3Q6xfe!#fe~!#fep!yO'!#dYg!y],C!y]&C!y]2C!#5fC!y`2!#_\$!yf%dp+01]p+01c!yk/p+01C!#sc-!x]$O2S6zeQ6z!yf,g!yI&!#E4$S6{!yf&EO2S6|!sC&c!yf&}p+01^fs!yi${!yi-|!yi%}Q3ufD!#d|~!#d|l6H!$hj$6~!#d|~]Q6t!#dr\e!w[%7!$}>$!wp+26O!#q/%^!xq+e!xj+D!#e'/!}K/g!}K${O1Q6|O3Q!x=&O4g04XOS71!y%&hQ70!xt&FO2S7!t8$dQ5tfzO7!%a^$!sw&hQ5mQ70O1Q7!$Jp%dQ5tO4Q!sr+!#Dc&!%@O$S73!t#&GO2S74!sC,sO2S75Q1vf|!t22i!t2$3O1Q74O3Q!sK$O4fop+01j!sg&!%,[$S76!t+&HO2S77fng04b8S78!};'!sS&2BO2S79Q76!};+76!{I%7:!s4$9!%8:$2O2S7;Q3<!sg&76!sZ+7:Q7:!sG%<!sG,!t]+OO2S7=!sT/1IQ7!$w2$O2O2g04bRS7>O2S7?!s5%oS7@Q7<Q7!%+iB!#<hWZ!{L0!sSB!$yd$]!#<h+!{u@!sY$!uu$4=Q4=!uh%4@Q4!{]'125!#4[$h!$A}'3O3Q3<Q7;g04cIS7A!wH%!%0|2!w]%!%1;3!vg%!%14&S7BO3O2eQ!sl<!x=$4Q!sN$3eO5Q!%2x,p+01!%2{5!x8%h!%4j>!sG%!z8%C!tv8!sJ+!%365!vZ$8!{K&j!{K$6O1Q77O3O2g07][S7D!tn'Q7Cf!$G}'!#D:O!#CpO[!#AeQ1]Q3df1O2S7E!{e%f2!$0+$!s:$F!#;@&@!#5T<!y/%b!~H$p+01Gp+01HO4!#:X%!{pA!#G#D3^!uGC!vq$!%=m&1If!%BZ$!#Sz+!u%/!t{%!tv$FO!sr%6O6!#QO/k!x8$CO1!#49%IO2O3!x,$O4!sI&lQ5!$R}&i!#Az$!sS'J!%c/$CQ19Q5YO1!tJ%S7GQ!$k%7KQ!$WJ0o!$WJ5KO4S7H!$WJ5LO!$WJ9[!$WJ<dO!$WJ9m!$WJ,n!$WJ+S7I!vQ%!v9&!$fJD!#hR1K!%jS$7J!#_L-!s$3S7K!$W-+7K!$W-%!$pW'6!$pW,!$p&%7LQ4mfRg07_Cg07a1g07b_p+01Y!$k;/j!#7o%M!s9$wQ1qf1Q4ofS!$k-1!sG0f0!sF,fHQ1I!sE$!$W3+jQ1OQ1mQ1O!$j~,O!$j~&7N!$WF,o!vn$Q1t!#<K$VO6Q!$g5<5:O1S7O!v4,P!y&;RO4S7QQ7IO3S7R!whF!w_8<!x-7!s+%_O1S7S!wz?!s$/S7T!x--T!x-&}Q4u!$g$,PO1S7U!x9,7U!sN&ug07dMg07f;g07g!}S$YQ7RQ16!$g'+fQ1!$g'87P!$g',21!{x6!$g'&]!$g'$7V!|&74]fTO4S7W!s?6MO4S7X!}86N!}887V!}18f!}1;o!}1,20!}1,!s$$2f2!}H%6p+01m!$^m'!ts5SO4S7Y!s?6LO4S7Z!u46M!#3F:\!#3F<e!u;;n!#3F,o!u9/Q16!#B3'7VO!$iq>!{a,p+022!tk5f0!x#8UO4S7[!s?6NO4S7\!uq6O!uq;^!uq=g!uq;p!x--1!x-1S7]f3!~f-!$kiY!}t5!s+$4T!}3%^!s,%_O1!s$IS7`!}e-`!}=%!$k]%[!}F%iWg07kEg07m!u6$\Q7]Q16!wY61!wY8VO4S7a!s?6OO4S7b!wY6P!wY;_!wY=h!wY;q!wY-2!wY1Q16Q56fWf2!zJ%!$mr=KQ59O1S7cO1S7!${H-25!tE&!$mR5yf3!v08XO4S7e!s?6QO4S7f!v06R!v0;a!v0=j!v0;s!#5S%g!v3%4!v31O3S7hf6!vM$!#6E$!$nKY<Q!$n6G7i!z?-!%&b$Q7L!$n6-2!%8E%7jg07nag080Og082=p+01_Q7h!#8l'!sV&!%]K$S7k!s9$!$nL/22!sB&l!$nL1!sS-f0Q!sE-!#=m$7kO2Q1I!sM$!#><'!t7$!#><%!#>%-2!v\$5!#>%']O6i2B2zLpB212BQ5CQ1qf6!uT,sO2S7mQ1vQ7jQ5Ff9Q4KQ!%:y%21!%:y'!$n#'7jQ5IO2S7n!s4$m!$mr$7oO2S7p!sJ,!#Rc$qQ7oO2Q!$mm2!uU$<Q1]Q5OQ7nQ7qQ!$m<^5QQ7jQ7j!vN'jO2!$l]$Q5SOBQ7oQ7o!sB'o!$kX$NQ!%;g%!uY,O4Q7peO9!xC&!|_54!|_8YO4S7r!s?&7Q!|O6S!|O;b!|O=k!|O;t!|O&s!|O%5!#3\5\Q!$df&lp+02!%''+Qp+01R!#gM-7lQ5dO2S7teQ7t!#wf$f9!y3&!%a7%7u!#Js%3O2S7v!sC,SO2S7wfTf:Q5cQ7u!#`U+7vO2O1Q7wQ26f0fP!#g@$!sw$Q26!#gF%!#g@+kQ5iO!#wE4f9Q5mQ7uO1Q7vO3Q7wfTO4!ts&:!tV&4!ts&x!ts&4O2S7y!ts+2;O2S7z!}4$fO!tv$x!tv-y!tv%z!$fM$P!#bM~!#bMd!$U+%!%F=&!#b?t!$TO&!vo${!#bIX25!sf&|!#bI,24!$TR,n!s7$!sQ$!zX+T!$HN7f:!xo$xO1Q7yO3Q!x6&!xr+;Q7|Q65!sv,fN!xP$|Q67!tD&6f2fO!xE~!xEgH!xE~1]Q6IQ!x;\6!x;&!$2Y$!w&$!x3%o!x-'26!#3`'U!x39;!x3$|!$Yb%!ws,!x5+<Q7}!}t&6O2S7~!tK+24O2S80Q1m!#|9$7}!}r-~!}r$80Q26f3fN!#3j%!$q6&!$G/5j!$G/'6!$rK$!#3z6<!t|$}O1Q7~O3Q!tK$!tx+=!th&7!v5%81Q6F!s9+22O2S82Q6ZfLQ5cQ81Q6GQ82!$ca$M!tn&7!tn'2!tn7!$?c%6\!tn<=Q5mQ81!$QF%Q!t>$!tn+>!t[&8!tn&!#jC&8O2S84!sC,}O2S85Q6cfK!tx$3!vu,84!vu%5Q26f5fL!u,&8!#7a&!$8s4j!$8s'6d!u,<>!u,$3O1Q84O3Q!tK$!u,+?!th&9!u,&6Q!$L~&29!$2B$8!~-$8fJ!t}$6Q6PQ87!$Y$$K!tp&9!tp'|!tp7!$25%6k!tp<?!tp$6!$Lb&!t@&O4!#u8$f@!t_&:!tr&8!vy&:O2S8!#;x&:!$+&$8:fkfI!ty$8!vx-9!vx%:Q3uf7fJ!u-&:!u-&!$+&5j!$+&'6r!u-3!#qE&f@!u-$8O1Q89O3Q8:fk!u'+A!tf&;!u'&;Q!$HF&2;!#C$$8<f~fH!ty$;Q6[Q8<Q3uf8fI!tl&;!zm'!#}c4j!#}c'6y!tl<A!tl$;!$GD&8<f~!tl+B!tY&<!tl&=!vq&<O2S8>Q8<p+026fG!tl$=!vg->!vg%!ty$9fH!#8,~!#8,e~!#8,~]Q6t!#8,\=!w@&?!#=B-<!#xe+!#Jk$!wN$=p+01Xp+01\!#xe7fB!xX$=O1Q8>!xX$!sf$!#wi&fCQ8?Q6a!t/%5tfG!#wD,fC!sb$?!$Dc%!sJ'!sb+D!th&>!t}&@!y?&>O2S8A!sC,sO2S8BQ1v!t+1D!t+$@O1Q8AO3Q!sH$!#[h$Hf!%b}%2?!t%&CQ6ifGQ!#x802?!#x8$8DQ8C!#x8'8C!|Q&E!s4$D!#x8+8F!#wo12?!#GT$8G!sg+!s\&G!#wo'S8H!s\,8C!sO/8E!sG%IQ7!ui$JO2Q78Q8HQ8JQ7@Q!s?$Q!#x:u_!zy0!sSB!%cG$aO!#x:SLQ4L!#x:%OQ4OO!#x:02@!#x:-!#x<$8FQ7A!wG%Q!#v$1!vp%4!s=4C!#x7/8K!#x7'!sl9!x<$4Q!sN$!#x752C!#x792@!#x7A2@!#ru'!sG=!zI$L!#x7;fE!{8$C!$EK%O2Q7DQ1qfFQ8Lf!$2_&!#x+}`!#x+Q7EQ!#wi'7{!#wiA2:p+02Ap+01_p+01`!#wilb!#wiUO!#wi?!tv%^!#wi5fF!wj$L!#w9'@O2O3!wg$O4Q5lfG!#wc'2A!#<,$!$BN%7Gg03e7S8M!#hl8!#a8'S8Np+02G!#W;5B!#Vq6fE!#Wg7jO4S8O!s?6cO4S8P!#Ww5d!#Ww77g!#Wp7|!#Wp9p+01F!#Ws$8Q!#Ws$FO!#aD28!#s[$2D!}&$!#i-<!#a>4RO1S8!#s@9S8!#s-,8!#s-+7L!#s-,MO1S8!#s-,8!#s-$S8VQ4mg083kg085Yg087Gp+021Q8!#s1/!$<x$!#s168N!#s1-I!vR4tQ4o!wp8D!xD8G!sR8lO4S8!#sL6eO4S8!#sL6fO!#]=9u!#]=<~!xK>H!xK&Y!xK%H!xK5Z!#s`'2FO6p+02E!#s`=C!ut8F!ut8kO4S8!#qA6dO4S8!#qA6e!{:9s!um8}!um>G!um&]!um%G!um3!y:0AQ!y:8!#|~07cO1S8^!z|,_!yQ&J!ti4tf0O4f1O3S8`O2f3!tP%6!|k&!vy&!#3_,8_!zA:!tk$O4Q8ZO3S8a!wk&!wi$!}<FKQ!%_P8S8b!}/-b!}/+8VQ4\!|e%95g08:cg08<Qp+023Q8a!vQ0EQ!|e;_!|e/K!uJ327!|e8!ua%C!y\8F!z08!%^^7fnO4S8c!s?6gO4S8d!z06h!|~;w!|~<p+01A!z:>J!z:&e!z:%J!z:3O3S8f!}'$!}I&6!za&!}'9!v:%B!uf8E!v:8!%h17fmO4S8g!s?6fO4S8h!v:6g!v:;v!v:@@!v:>I!v:&i!v:%I!v:5!y}0FQ!}PAKQ!}H/j!z4&L!tM327!}H'O2f5!tG%!w;$H!w;'g04ma!}G,j!z{:!tb$O4Q8fO3S8k!x/&!x,$!}G4!#}_1!#;f7<!s%:!sV$29!}t7!s$AS8l!~:-l!%tk2=O1!#<:+!s7&!#<?%mQ!&#3%NO1S8n!w'0!#3f/KQ3K!tG7o!t$&8nQ8o!%ki%8>?g08?mg08A[p+025Q8k!#r65!vx%G!~w;D!{78!sU7yfJ!sR8oO4S8p!s?6hO4S8q!{c6i!{c;x!{c@B!{c>K!{c&r!{c%K!{c5!{e%!#EJ7<!ye-!w[-4!&`~%S8s!s,%t!s,%!'1K'p+02M!tz4!&a'$!$$s3!#9+$8!xI3vO4S8w!w{9H!w{;!#Ff8!sU7yfK!sR8pO4S8x!s?6iO4S8y!w{6j!w{;y!w{@C!w{>L!w{&z!w{%L!w{7O3S8{!$%h$Jp+02I!#GJHKQ!#GB+S8|!w<3}!~$-}!$;M+jQ!#F{&CIg08E7g08F!#iL%8{!|k,!ww;I!ww;!#CK8!sU7y!$D]64]fqO4S8~!tN'O!wg6k!wg;z!wg@D!wg>M!wg%90!wg%M!wg9!#9M/JQ!#9MC!|N+S91!#9M%!#NC4_!#9M,9!tK%6!y;&!#Cl49!tI$O!uW82!#4d+!w};J!w};!#K@8!sU7y!$=<64]frO4S9!$;h&!#I#41Pfl!w};{!w}@E!w}>N!w}&3!w}%N!w}9O3S94f8!vs$p+02K!#FvG1!#<L@!sM+!s%-2xO1S95O1S96!xg'7O1S9!#5c1!s$?S99!}i,99!#H#/!#<q$m!#<l,!&7R%9:!sC$^Q1JQ98O1S9;!sK'^Q9;!#<7&HSg08JAg08Kop+029Q94!$/G6!yd$K!ydDK!yd;!#7F+!$P55y!$E{64]fsO4S9!$:\&!#RN41Pfm!yW;|!yW@F!yW>O!yW&=!yW%O!yW;Q16g0349S9>!}B$g03dWS9?Q!$=;78tO1S9@O1S9A!xF'p+02!$2q327Q1r!s[$=!sL$4S9B!wT9L!wTDL!wT;!#6{+!$HC5y!$EP64]ftO4S9C!tA'g!wT6n!wT;}!wT@G!wT>!&BB%9D!wT%P!wT;O3S9Ef:!~Q$p+02M!$>[?!#<$:!s%$7^O1!s$CS9F!}I-F!|\&37BS9GQ4jQ!}4%1;!$Q[$9HQ1JQ20O1S9I!s^&9HQ9I!}<'M]g08OKg08Q9p+02;Q9E!#9P/!$UP$!'-Q$3=\S9J!&B-%Q9?!#8c&S9!&QJ$!#kA$8Q38Q9J!&%<$S9L!sO$Q!'@%'2f1O3S9MO1S9N!#d$$!sC,1f0O3S9OO1!sn,!$_S$9P!t?&1000S9QQ9N!sI,3f2O2S9R!sI-g08Rg!tR%f0n20010!s#$12!s-%!$=>$!&+I&9S!u7&9QpB1!s>$1!s>$T!#a_$NQ1m!uY'!#iwzg05g;!#p\T2sQ2tQ3UO!#p/%6S9U!#jgX!we%Q1mO3Q7>!w0'V!#ju@Hp+02Op+01mp+01n!#ju&O3i2C2H!#pr$C!|b%2MQ2\O2g08SHS9W!yu,!%+/~!%+/D6B!${SLS9X!u$'!%&%,1]Q1mf3O2Q1lf3!%%dGS9Y!v_%G!#3@&1kp!$]>&m!&yy'2!#{\%B!}N&!#767M!#76CM!#76:!#B4+!$Za5y!$Q,64]fuO4S9!#7e&!#]441Pfo!#76:~!#76?H!#76=!&E;%9[!#76$Q!#74:Q16!$gt:!#;G0!&D'&!#;+:N!vtDN!vt;!#?s+!$YV5yfQ!vt8vO4S9!sU'!#U141Pfp!vt:p!&dN$!vw>I!vw>!&Av$S9!#h$%R!vw;O3S9^f<p+02P!~S$Q!$ieV!sD2cO1!s$IS9_!#;>,_!#Ea%[Q!&VZ%^Q1!#Pl'^Q1!#Pl%6cg08U0g08V^g08XLp+02=Q9^Q16fF!|g'^!|g,!xz;OO4S9`!x}BO!x};!#AD+!$Zz5y!$Wp64]fwO4S9!$[j&!#V341Pfq!x}>A!x}@J!x}>S!x}&b!x}%S!x}=Q16Q!#EY%Q!#ET5KQ!#EL$!xQ+p+02U!tF66cO4S9d!wIBPO4S9e!wIBP!wI;!#P68!$_<7!$Rw64]fxO4S9!$\w&!#Uj'!wV/r!wV>B!wV@K!wV>T!wV&!$]1%T!wV=O3S9hf>!}{$p+02Q!#E`K!#P?$:!}4?!$]%,9!$]%%9GQ4[!#EG%!#E?$1zO1S9j!#E?,j!#E?&Z:g08[hg08]Vp+02?Q9hQ1!$AH&9?O2S9k!}H'h!}HE!#6B+!xz;Q!xz;!#7]+!$b75yfT!xm8yO4S9l!tc'!$kD4Pfs!xm>C!xm@L!xm>U!xm&m!xm%U!xk=!#;?>!}:0!#R,&!}%DR!w&DR!w&;!#5b+!$\j5yfU!w&8zO4S9n!tc'!&V76t!w&>D!w&@M!w&>V!w&&o!w&%V!w&=O3S9pf@!}?$p+02S!#;JB!#Z5-!#;J:<Q2!}/<!s$5S9q!}A-q!#ow2yO1S9r!#Z4+9r!#Z4%s!#;q+22!#;q+22!#;q%Zg08_Dg08a2g08b`p+02AQ9pQ16fK!}O'p!}O-!yTCSO4S9t!yWBS!yW;!#7A+!$w]41yfV!yW8{O4S9u!tf'C!yW6u!yW>E!yW@N!yW>W!yW&!$CF$2W!yW?!#;|A!y2-8sO1S9wO1S9xO1S9!xI$!'R+'p+02!v842vQ6ZO4S9{!wlKTO4S9|!wlBT!wl;!#6b+!$~Y41yfW!wl8|O4S9}!tf'!$|j6v!wl88Q!wb;O!wb>X!wb&~!wb%X!wb?O3S:0fB!~c$p+02U!#ZjNKQ5sO1S:!}p=:!}-+SQ:2!#<3'9s!#<3+!%+1'!s2$!#<'&dNg08f<g08gjp+02CQ:0!y^$!#;x&!s5%!xaJUO4S:3!xaBU!xa;!#8A+!%#;41yfX!xa8}O4S:!s?'9!$5?6w!xa9]!xa;P!xa>Y!xa%:5!xa%Y!x_?!#;|>!|z0!uc'!|iMVO4S:!#tkBV!w-;!#5p+!$~h41yfY!w-8~O4S:7!tf'!s^5Pfx!w-9Y!w-;Q!w->Z!w-&8!w-%Z!w-?O3S:9fD!}9$p+02W!#PLb!|v=!s$1S::!}+-:!#PG5|!#PG,!&v`$!{g$g08iXg08kFg08m!uX$EQ:9Q16fM!},'9!},-!y-LWO4S:;!y-BW!y-;!#Eu8!sU7yfZ!sR7p!$4@$S:!#B?&9!%&=6y!y>9i!y>;R!y>>!%Ah$S:!#o?%[!y>A!#PeDyO1S:!%&#'p+02]!u]8!vc-!wdMXO4S:?!wdBX!wd;!#65+!%-L41yf[!wW;AO4S:@!ti'l!wW6z!wW9e!wW;S!wW>!%9y$S:A!wW%\!wWAO3S:BfF!~A$p+02Y!#PfN<!#Pf%S:C!}V;D!}V-D!#Pi7!'2s'!s2$!#;\&nbg090Pg092>p+02GQ:B!#nz/XQ9KQ9SQ!#l4&Y!#l4%!$T]T!%do,9U!$T]F!&X{$0O2!#o?&!#ju0!$T`4!vx$7!$T`'3!#jV/XQ2\O2Q!#jQ$!#hO&11Q5p!%gM~!%gMcBO8O8S:E!%gPf4D!#jn7!$g{7!vp-S!xf$p!$xd-!}x%9!%f{&!#k%,!yU%!#37RYO4S:F!#37AY!#37:!#>>+!%0|'!#37-\!#37:BO4S:!$YZ&!#S;'!#37-{!#378r!#37:T!#37=!%IS%:H!#37$]!#35@!#B2=!#7]0_!uR8!vK-!wLMZO4S:I!wLBZ!wL;!#Ko8!sU7yf]!wY;CO4S:!$R[&!#Q='!wY/|!wY9z!wY;U!wY>!%Gr$S:K!wY%^!wYAO3S:LfHp+02\p+02[!#B]E!#Bc0!'-w$!s$;S:M!#7l,M!#BD%u!%?Z$!wA$g093lg095Zg097!tX$IQ:L!#7W/!+7G$wQ1qfJ!}{%\!%V$'U!$bt%Z!'B/%6fUS:N!xD%1!}y,LQ!#u|4!yl%Z!ylV[O4S:O!ylB[!yl;!#Lz8!sU7yf^!yl;DO4S:!$<X&!#S='!yl/}!yl890!yl;V!yl>!%J,$S:!$d%%_!ylC!#C3-39!$3H89xO1S:R!yC,p+02!#LB5!x^&S:S!v$8!w--!x/M!sv$!'9R&!x/;\!x/;!#M{8!sU7yf_!x/;EO4S:!#o^&:!sa5P!$c561yQ93!x/;W!x/>`!#][%p+02`!x+CO3S:VfJp+02^p+02]!#C`H<!#373!#3404]O1S:W!#34<!s$1S:X!#3B,X!#D0+u!#Nc%9HQ!%c+'!s2$!#D0%996g09:dg09<Rp+02KQ:V!#3W/!'7B$!$2E&0f0O!+;U$!$Ec%1!$3{1L!sC$Q9M!$3^%9O!s@'P!s]&1000S:YQ9M!s@'R!s@-g09>@!$3;C>!s+$!+95&:YpB1!s;$112?!#5L$!wS$^Q1!'_^\!$24$!+?@,!#F/C!%Ne$f0!uB$!#Em'_!${++!#Eh/]!#Eh-]Q9XQ!$-N&W!u7+;p!%'+'!$-N5!wp%!~G8\!~GV]O4S:Z!~GB]!~G;!#S/7!#>$61yf`!~G;FO4S:!#[m&!#Y|'!~G-p!$aB81yQ9=!~J;X!~J>a!~J-a!~HC!$C|$Fo!$Y@::RO1S:\!}K'p+02!$1P4y!xK$O4S:!#Sx9]!x%V!sv$^!sB&!x%;^!x%;!#SY7!#<=61yfa!x%;GO4S:!#Ed&:!#t$5p!$iY81yQ9D!x%;Y!x%>b!x%-b!x%CO3S:`fLp+02`p+02_!#CCQ!s84!%s6@!s$,S:a!#7@,a!#C\/!#X{$g09>`g09@Ng09B!~K$MQ:`Q16fR!~G'`!~G6!y`%_O4S:b!wY8!x_-!y`M!sv$!zt'!y`;_!y`;!#N&7!#=n61yfb!y`;HO4S:!tv'!#Zp'!y`2!%%>7Q9[!y`;Z!y`>c!y`-c!y`E!~e%M\S:e!#N_8!~`+S:fp+02eQ1yg03OCS:gQ4Sp+02ZO2S:h!s0$!u=5!zd$O4S:i!v?8!wE-!xFM!#6q+!xC;`!xC;!#Nl7!#7j61yfc!xC;IO4S:j!sB&:!%-X3!xC%!$~G7Q9!#o$;[!xC>d!xC-d!xCES:kfNp+02bp+02ag03OjS:lQ11Q!wn&g03PFS:!#NI$Q!#^BW35!%3y+!%<dU!&\=%rQ1hO1S:nO2S:oQ!+ZPO5T!'@e,!sl$pO2S:qO!%EZ+!%=4J2|!#D:$>O2S:r!s;&:n!+W7$lf1Q:p!$HR/!#AG'[p+01k!#`6'2O4g09Cj!|Z+!|C'!xx4!|G%4Q:kO3S:s!wv/!#7u3!#T'3!s>0<!s;4!s%'97!#7j6t!s;5!sC,u!#8/,u!$+{12vO1S:v!$+{+:v!$+{$:wQ!$U{%PO1S:xQ1JQ:tO1S:y!sS&:xQ:y!#Hu&EKg09G9g09Hgp+02OQ:s!#8b;!#R}7!vE$O4S:z!}W8!~]-!#3[La!#3[Ca!#3[:!#T[7!#?D61y!&228p!$A{$S:!t|':!%/[4Pp!$lV81yQ9b!#3[:\!#3[=e!#3[,e!#3[D!$vy@!zC'9wO1S:|O1S:}O1S:!'xP'p+02!$_Q4@!~`$fO1O4S;0!us'!'jf4!x`$bO4S;1!v\8!wb-!x`Mb!x`Db!x`;!#U47!#>D61y!&'L8p!$C,$S;!$>9&:!%?i5p!$m981yQ9g!x`;]!x`>f!x`-f!x^EO3O3S;3fPp+02dp+02c!#E@9K!#446<!#4L9!s;14]O1S;!+G<%S;5!#4I:!s$5S;!&9a'SQ;!#U[$Q4}Q:wQ!#4?$!$mJ$;5O1S;7!#}k+;7!#47&JUg09LCg09N!$i:%;3!#47+!zN+!zE2!#Om7!v<$O4S;8!xZ8!y`-!z^Mc!z^Dc!z^;!#AX,!yn5y!&548p!$Di$S;9!sB&:!$Mt3!zQ%!%9#7Q9m!zQ;^!zQ>g!zQ-g!zMEO!#45%!#F+:!#3u'S;:p+02i!#3i%2{O1S;;Q;!$&F&!#3s+!#Qp3!x;%dO4S;<!vD8!w=-!x;Md!x;Dd!x;;!#:8,!$[E6g!x;;MO4S;=!u^'!$zU5p!$nr81yQ9o!x;;_!x;>h!x;-h!x7EO3O3S;>fRp+02!#A^%!&$N$;;O2g05Fc!xT+!x='!tb3@Q;;O4S;?Q;>O3S;@!st0!#4\5K!s21<!#4\9!s>-2vO1!s$KS;A!#4B,A!#4B'4uQ4uQ:wg09O_g09QMg09S;p+02SQ;@!#3{,!$,A&!z_,!$[&5!uT$O4S;B!xh8!ya-!z_Me!z_De!z_;!#<7,!$ft6h!z_;NO4S;!$G}&:!#xL3!z_%!%5#7Q9v!z_;`!z_>i!z_-i!z[E!s$%!#3v;!#3y$}O1S;D!xo,Ep+02kQ1yQ:g!z<$Ip+02`!{:$S;FO2S;GQ;!#~_&!x^6!{K5!x^$fO4S;H!vg8!w`-!x^Mf!x^Df!x^;!#:7,!%FU4y!%=p6!x^%OO4S;!#}'&!#Xd'!x^2!%5f7Q9~!x^;a!x^>j!x^-j!xXE!s$%S;JfTp+02hp+02gQ!#S?$!w{%:mQ;!%GZ$!#S6~!#S66!#R{$!'0\1;;O2O3S;KO!#S9F;KQ5TQ!#R~Q!#Rl,!%ab$!{-%LO2Q1lQ;L!#Rx;ap+021!#Rx-!#J[-!|5'!xX5;FO4Q;JO3S;M!wN0!#EQY!s%12wO1!s$KS;N!#7s,N!#E7-!%3[-2wO1S;O!#E7,O!#E7&Tig09VWg09X!uf$UQ;M!#RH7!#3+%a!x@%!{7'!~{6!#RO3!~{%gO4S;P!}+8!}}-!~{Mg!~{Dg!~{;!#@w,!~@5y!&Fr8p!$N@/!#_A'!~x2!%<a7Q:5!~x;b!~x>k!~x-k!~rE!s$'Q!$D{=KQ!#8U+p+02m!td4@Q;OO4S;!$cI5!xo&b!xoC!#R^4!xo%!#<R:!wn-!xlMh!xlDh!xl;!#?+,!%O[4y!&C78p!$O~/!#XR'!xl2K!xl98!xl;c!xl>l!xl-l!xdE!s$,S;RfVp+02jp+02i!$%VB!#4T@!#E^99!#RbM!s$,S;S!#4[,S!#40&Z3Q:w!&`i%!$pc%!tr/<Q96O1S;T!so/!$[z,;!$[z&9Zeg09\Sg09^Ap+02WQ;!%lw+!z|&c!#8k%V!s9$!%7K$9_oS;WQ;Of0!%7K/!sI$!$&K,;W!$%_$!%7E$1]f!,:&$;X!$&Z%1]f0!#ee$!sU'2!s5$!%7+,;YQ;X!sF,3f2!sF0g09`L!%7%J!tm&;Y!%6~-f0Q;O!ub&d!ub&Z!&-3%!#>OU!#>D8!'u@93O6Q34!,DO,!#>%B!,5J';O!#3X$~!#>/D!s+$!&0U&3=f1Q3>!&$B$;L!sn$!$GI3!&0:%2|!~[%2!s,$p!&N1$!$+X3Q;V!$+V&Q!y;%!#A}~!#A}7!':q$!#AgO!'BR/!#AgM1mQ!#A],!%7'1!#A]'dp+024!#A],!$/7&!|m%!#5H4;V!#8m>!#\m3!#8m$!#Ha:!#7o,!#8mLi!#8mCi!#8m:!#K;,!%\M4y!%Re6!#8m$!$[U+;!${r5p!${;81yQ:!$/o;d!#8m=!&v],2m!#8cD!s$'!#j>AKQ:|O1S;[O1S;!#|E+;!wN$!&s>&!#>Z7;Z!xa?!&c\5p+02!#BG:!wc-!xaMj!xaDj!xa;!#Dy,!%Z:4y!%Qo6!xa%!$\_+!#bo'!xa2!&oy8:A!xa;e!xa>!&ox,2n!xYE!s$,S;^fXp+02lp+02k!#KlB!s22<!s>B!#=/&S;!&mFKO1S;!&mH,;`!#\s+\!+d0+1JQ;_O1S;a!#K~,a!#>'&`lg09bZg09dHp+02YQ;^!$A?/k!xg$!%z=5;]!%z=,3!#F'4!+<P$!&x4$2BO2S;!#Ht+!#G>=f!#G>C!%YC5!w\$!{l;k!{lVl!{lDl!{l;!#62,!$zx6o!{l;UO4S;!$41&;!%#i5p!$zN81yQ:K!{o;g!{o=20!{o,30!{eE!s$,S;dO3O2fZ!|Q%6p!#6;$!#Ct%!u7&!xP=e!xPD!w[5y!x71!xP2j!xPVk!xPDk!xP;!#MK,!$zg6n!xP;!$^f+!#kr'!xM2!'$G8:H!xM;f!xM=1!'$M-o!xCE!s$,Q16!&v|8KQ;!$Cl-!~R?!|0$!,UD$4Q;dO3S;e!yF&!yD$!#Me?!#6%4!sJ$!,ZA<!s$%S;f!#5c,f!#5c%\Q8mQ4_!tb,MO2S;gg09f6g09gdg09iRp+02[Q;e!#LV2m!sV&h!s9$!&t?%!sA%n!sA&iO!&tL0;h!&tL$!sg+B!&Ah&!&tV$mQ2BQ26Q2M!'3l+!s8$O2S;jO2O5!#DG'!&tJ$Z!u2+1sO2S;kQ1vQ;gQ5Ff]Q1!,9iq2M!#bF$lO!$OfK!,2/+!v/%m!&Ku0m!&v14;g!&v1$;n!s4$k!&v1$;oO2S;p!sJ,!v1%qQ;!&v1C;nQ;!&v1c;gQ;g!x3'g!&v10;oQ;!&v1&;!&v1$1!,<2b;l!+8D$;r!wN$!,<2R;!,IA$S;s!,<5/!w90O4Q;peO9!{@&!#4'%!#7A<g!#7AC!$#J5!t@%!#7A9l!#7AUm!#7ACm!#7A:!#F<,!$3I4y!%Wn6!#7A$VO4S;!%>q&;!&>>4Pp!%2X81yQ:!%8k;h!#7D<2!,N$$S;u!#<n$1!#7=D!s$,Q16!t3$!'hL~!'hL~!'hL9!#3z'S;v!#T\Al!'hOO!|o&!sU'S;wO!+eVN;x!w4'!+3%<MO2S;y!#UY%y!'a}0;y!&S7+!%esC;z!}y%hp+02op!%}C&Mp+02N!'$8-;i!+dw,ZQ5FQ8vO2S;{O2O1S;|O2S;}eQ;}!&mj%!&_`&o!t{&~Q;{!s9+1OO2S<0fof^Q5cQ;~Q;|Q<0Q26!t\$1O!&it%oQ2MQ!+ei0!&it%1I!sA%O2S<!&U|%!&j2%MO!&mu7]Q5mQ;~O1Q;{O3Q<0fo!&of'^!tg%3!#9H%<2!tz+3!,T:%<!+|T$!+4T$<2!t}$3Q26f1p+01!&uR%!sf$Q!'&>5gQ<!'P[%!'jc%!tr:^Q5mQ<2!tr+!tC%!tu+!#?;%3!#;|$S<4!tu/2;O2S<5!vT$!tu&4!tu$5Q26!'D+$N!'&=~!'&=j!}L+O!'&=z!v[%6O!&kyW3!sf'7!&ky,31!'&=+2k!s7$!sQ$!|X+Q!&}08_!x^$4!x^+!x+%!x^+`Q<7Q;{!sv,!xF&7Q;|!tD&6!'DE$M!'&@~!'&@j!xH~IQ!x>\!#6K%<8!x>$!w,$!x6%l!x1'33p!&%%&R!x69`!x6$7!x6&!wv,!x8+aQ<8!}c,!+LB%<9Q1m!xA&8!}a$9Q26f4p+01!&~5%!tl$Q!'&+7<1!'&+-!#3X:a!th$8!yx+9!'&+-b!t^&4!uy&:!tq,4!'&+$<;Q!+By&<:!tq$;Q26f5p+01!&~6%!sd$Q!'&/7<1!'&/-!tq;b!tq$:!tq+;!'&/-!+'8%35!tq&<!tq,5!'%}$<=Q6c!tq&<!tq$=Q26f6p+01!&}y%!sd$Q!'%s7<1!'%s-!tq;c!tq$<!tq+=!'%s-d!t^&6!tq&>!tq,6!'%s$<?!tS$!ts&>!ts$?Q26f7p+01!&~$%!sf$Q!'%v7<1!'%v-!ts;d!ts$>!ts+!tC%!&~''!'~m%37!tu&@!tu,7!'%l$<Ap+01i!tu&@!tu$AQ3uf8p+01H!tu&7!tu&!'%e4<1!'%e-!tu2!&zE'e!tu$@!tu+!tC%!tu+f!tb&8!tu&B!tu,!}X%S<Cp+02<!tu&B!tu$CQ3uf9p+01G!tu&8!zT'6!tu62!'%n+!tu;f!tu$B!tu+!tC%!tu+!'{s%39!tu&DQ;{!sK%33!th&D!th,:p+01F!'%]~!'%]j!#7J}t!#7J\:!w+&E!#<b-9!s3$O!#7H'39!sQ$p+02Up+02Y!'%]8g!xG$D!xG033!'$y'hQ<E!#<b%9Q5tfl!'$W-h!sb$E!#86,9!'%]-!'{%%3;!t}&F!zz,;!#YB$<GQ1v!sz1i!sz$F!t^+G!'%S&2Ef!'zt%3<!sw&HQ;{flQ7@!'$j-3<!#ie$<IQ<H!#I{'<!%,T$S<J!s4$I!'%S+<K!'%S13<!#Fb%L!sg+!s\&!,bw$O2O2!sY6OO2S<M!sY3M!sY,7!-A9$1!'%MtV!zi0!#NKGX!#Nz+!$k?I;bQ;m!$$1%sQ1IQ;b!vc$S<NO!'%X03=!%,R+Q3<Q<KQ7A!wH%Q!'#H1<!'#;&!s=2MQ!'%T-<O!'%T'!sl9!x=$4Q!sN$!'%T53@!'%T93=!'%TA3=!'%TA3=!&}%'!'%Q8j!{6$H!{6&!'%Q'k!tO,!{1$PQ8vQ!#5a3!'%_q;v!'%_]<6O!'%_@37p+03>p!%E@&]!'%_k;w!'%_T2M!'%_?!tv%[!$+<'!'%_,k!wx$P!#40'PQ8v!'%Y$!'z>+3>!#;p$!sJ&7G!'cv;KQ;[O1S<QO!#l$,D!#]G3!#l$-3!'7E%<!$&j,!#aj;39!#ajB2!#aa/39!#^T4!s?%?O!#`'83>O!#azS!ss-!#az9!t=71tp+03<!s?+:!$&O8!&c'8p!#a$:p!$Q1$S<!,ZS5p!$ES81yQ;!%y#6_p+02:O!#b5<C!#wz,CO3!s$OS<!%]C$3Ap+03@!#qXK!s;+!s>$!,p`E<!'+s'SQ<!'x{&\Q7LQ4mQ<Rg09k@g09lng09n!~$$nQ<T!#qP13!'8f$S<!$?$&!#qP+3A!sA&W!#qP1<V!#qP$<V!'fv,!so$Q1mQ2B!#qF/!'~4$!#qC3!t2'?!#?#%XQ1vQ<RQ5Ff3Q!#qCd!-LF&!#q,J;b!#;@0@!#p{4<R!#p{$<Y!s4$X!#p{$<ZO2S<[!sJ,!#@+$\Q<Z!#p{B<YQ<\!#p{b<RQ<!,Tw&<R!#p{0<ZQ<Z!sB'Z!#p{h3V!#p{$<]!#p{X!+N7%<^!#p{2!w9,O4Q<[eO9!zk&!}Y%!#67=:!#67Q:!#67:@!#67:?!#67U@!#67C@!#67:!$<0+!%9u5yp!&mS:!#Q#&!s?8bO4S<!$fn9!$u&6!&/y%22!#5_%!u[82;!#6A=D!#6A,D!#65D!s$,!#qM~!#qMz3W!#IQC!#pxN<!-Vz1<`O!+b\c3iQ1lQ3h!#pc03hQ!#pcK!}^%;p+03Bp+02!xq$`p+02a!#p`-<W!#p`1p+0!-g]$O1O2S<aeQ<aQ;xQ!#qZ%3<p+03C!ss,p+02b!+[;33B!#D:+S<beQ<b!#]@%!'aw%3C!#:N%c!tE,@O2S<d!sF,MO2S<eQ8vf5Q5cQ<c!ty,<dO2O1Q<e!'q&$!+[<%!s{$Q2!#][&!#Yg-;!#qK$!#Yr&BO!#]U74Q5mQ<cO1Q<dO3Q!tK$!#_J'!,Jp%3D!u0&f!u0,AO2S<!#Z,&!-9?%<hp+01EfD!u2$f!u2-g!u2%h!#oz'd!u5&D!u5&!#sp4;j!#se/!u5:5!u5$fO1Q<gO3Q!tP&!u7+!'}F%3E!u7&i!u7,!s6$!#U@&E!#T9%kp+01g!u7&!#vx,<j!u7%k!#li'c!u7&E!u7'S!u77!#t&,!u7:6!u7$iO1Q<jO3Q!tP&!u7+7!to&F!u7&l!u7,CO2S<m!uW,;O2S<n!vs$!u7&l!u7-m!u7%n!#ia'c!'w[~!'w[k!#A_&!#tD|!vu$oO!#^`XG!sf&p!#^`-F!#tD+3@!s7$!sQ$p!%Bm&f!#o487!xx$lO1Q<mO3Q!x9&!xx+8Q<p!xk,DO2S<q!t',!x`&p!x`-qO2!#Ol$F!#mR'b!'wx~!'wxk!xb}IQ!xX\H!xX&rQ!#t^&G!s,%A!xK'3Hp+02cp+02g!xP98!xP$pO1Q<q!#cN$!x'%!xR+9Q<r!xR,EO2S<s!tN,4O2S<tQ1m!x[&r!x[-s!~=%t!#q:'a!#4N%H!#8n&4!#8n6!#tx,!#4N99!u&$rO1Q<sO3Q!tN$!t~+!++{%3I!v;&u!u3,FO2S<v!sF,2O2S<wQ6Z!u3&!+-t,<!+-t$<w!#qR'`!u3&!$A$%!#u:5;!'xC/!u3;:!u3$uO1Q<vO3Q!tN$!u3+!-0a%3J!u3&x!u3,GO2S<!#I6&J!#uG%zQ6c!u3&!+/1,<!+/1$<zQ26!#qh$_!u3&J!#8h&}!#8h6!#uT,!u3:;!u3$xO1Q<yO3Q!tN$!u3+<!tk&K!u3&{!u3,HO2S<|!sF+!#ua$}!t`$!u5&!+lg,<!+lg$<}Q26!#r$$^!u5&K!u5'|!u57!#un,!u5:<!u5${O1Q<|O3Q!tP&!#r$'!'~Q%3L!u7&~!u7,IO2S=!#T/&L!#u{$=1p+02>!u7&~!u7,=0!u7$=1!#rO']!u7&L!u7&!#v04;!'xo/!u72!#np'=!u7$~O1Q=0O3Q!tP&!u7+!'~r%3M!u7%=2!u7,JO2S=3!sF,6O2S=4p+02Q!u7%=2!u7-3!u7%4Q3uf;p+01\!u7&M!{d'6!u76!#vJ-!u7:>Q5mQ=!t'$3O3Q!tP&!u7+!'~|%3N!u7&5!u7,KO2S=6!sX%3H!u&&5!u&-6!u&-<p+01[!'yC~!'yCk!#9P|t!#9P\O!wF&!$4H/NQ!#vd+H!s7$!sQ$p!$y_&n!#vd8?!xa$5O1Q=6!xa'3H!#v$'@Q=7!xT,LO2S=8!t<%5tfD!#uu-@!so$7O1Q=8!#:I$N!#vq-!'y3%3P!u2&9!s|,MO2S=!#8g&P!#^}$=;Q1v!t/1A!t/$9O1Q=:O3Q!sH$!#v~$Z!+$o&3!#:4$S=<!t+,NO2S==fD!#w3+=<Q=<!#P>'=!'|t$S=>!s4'!#v~&=?!#vK2!-#}%=@!sg+!s\&!-6`$O!#v~5!-$;%=A!sY3AQ!#v~~!#v~-!#ar+!#TQF!#v~Xb!#yR%^Q!#vs4R!#vs0=?Q7A!w=%Q!#tg1!vf%4!s=4A!#tt-S=!+rZ+!sl9!x2$4Q=!+rZ93U!#vs:R!yU&C!#vv=R!#vvBR!#vvAB!{-$<O1Q==!#vv,CQ=Cp!~;$!#5h3!'yLrW!#vk^o!#vkBLp+03Sp!$;b,!xl%Q!#vkb<`!#vkUB!#vk@!tv$0!#vk6C!wm$!+r4'!wa$O2O3!wm'!#vw$DQ!#vw'S!#<E$!sV-P!+rg$!+r%;!#vy0!&m&4!#vy/T!t,%!#g;'!#ge<N!#geQ!$gB7!tA$O4S=!#x`3!#gh$!$vY+!#ghL!$hu+!#gh:!&k\:3!$XY+;!&+18!&,l8p+02=O4S=E!sB96!t>6Pp+027O!#gh<F!#gh0!'/k'2!#gX3X!#gX,!&klA!s$3S=F!z`%Vp+03U!&&=Q!s/4!&WQ:!s$3S=G!#w&+=G!&&=/!&vg$!'Qp,2!'Qp$p+03Rg0:0Jg0:28g0:3fp+03CQ=FQ16f>!|k$B!s4%!vt4!{K0U!{KLO!{KRO!{K;UO4S=!%R28!zM-!{KMU!{KD!&nF:3!$&4,t!t{8!&168!#K+%S=I!sB97!{K;8!{K>G!{K2!+hW5!sP&Y!{K-Y!{?E!s$/Q16g0:5T!w2$!&Ls%:64S=J!#}O$!s>+3S=KQ2[Q=KO1O2Q!sF/U!sF&L!sF$LO!'}|B!s%-6XO1S=MO1S=NO1S=OO1S=!/5G'S=Q!%#i%!%eu83VO4S=!-dj4!{70X!{7LR!{7RR!{7;XO4S=!&K683!&gdU3X!{7D!&ga:!{P7!#wc$Y!u3:1!&[c:2AO4S=T!sB9:!{G;;!{G>J!{G2!}$4!{G+\!{G-!&g~C!s$4!'~@$3ZO6!|/&f0!z{,V!z{&U!$-@&m!tH$!->v&!&,,$gO1S=VO2S=W!{w$O2!/y-44Q!/y-+Q2<f2Q2vO2Q6ZO3S=X!s>,3Q4]O2S=!{>$_!sX/4Q27O!/y$%=Z!s>,5Q1tO2S=[p+03bO3S=\!sC,6!{U'O2S=!#La&c!#Gl%^O3S=_!sS,7Q1>O2S=`!vg&S=a!sC,8Q1LO2S=b!sC+c!sC,9Q28O2S=d!sC+e!sC,:Q4yO2S=f!sC+g!sC,;Q:WO2S=h!sC+i!sC,<Q;4O2S=j!sC+k!sC,=Q1`O2S=l!sC+m!sC,>Q7SO2S=n!sC+o!sC,?Q1zO2S=p!sC+q!#E,$!#Y7'!$~;$Q8vO4S=r!sC&!+W^%3nQ1|!#Tu$mO4S=s!sE&!#SG&o!#cM$6ZO4S=t!sC&!#R^%40!/rK+S=u!#L`'44!/rQ6p+04!#GH&!#L]:41!#L]A41!#L]7S=v!+6+C!s+%=M!#6k$!%^S,S=xQ2ZfD!u0$!|F$43O!/s2~!/s2K!}//!'`0'5Q!/yP%!|w+=Yf7O3Q!|U+!|K%c!|}+!|9+!#fJ$S=y!sA,!|+$]!s6,b!s62d!s62f!s62h!s62j!s62l!s62n!s62p!s6+!zq0n!zq,!zn2o!zn+n!/z//!zN&!zk'!zh21!/z52p+045!ze;2!zeC2!zeC2!ze8!#>jDKQ=N!#GG0z!zZ+5!zZ%4!zZ~!zZP!w#$!#_/&]Q2;O2!+{Q$!u[3!#@h'!%dL6!%cR6!#@b/_!#@bKY!#@bQYO4S={!sB9_O4S=|Q!#>?63!&MoU3!&#'+!#@e:!&Ml:3!&tp;!&HR7p!%a?:p!'w1/!#@k4!#@R$!&Mo8!#@$$Q!#@R0:!#Iw5!sP&!&Mi,3!&MiE!s$/S=}O3O2f;p+03a!#@U$`O3i2D4Cp7!#`x$Di2E2KW!s2$Ei2F3KN!s3%Fi2G3Hw1!s3$Gi2H3Hw!zn%Hi2I1wpB012I!#\J%1m!#el'1mQ=!-CF$3S!#@~5!sT&3S=~!#6t-!xz%!#6w3a!#6w4b!#6w$>0!#6w1[!#6w1[!#6w1[!#6w1[!#6w1[!#6w1[!#6w1[!#6w1[!#6w1[!#6w3l!#6w;m!#6w'l!#6w23n!#6w:3o!#6w63!#6w:0!#6wB0!#6wB0!#6wI!#>2,3!#6V$2!#>2~!#>2[=~!#>$0!#HG$=ZQ=\Q=_Q=aQ=cQ=eQ=gQ=iQ=kQ=mQ=oQ=qQ=rQ=sQ=tQ=uQ!#AU6!#9P,!#A+~!#A+V!yX$!+v:%3\!-[1$!yX$!&v#0=Qp!#Iv$!#4^31mO4S>!%Hf@3^!#9OKX!#9OB=!&HN83^O4S>!%`M3!#9<$!&fgU!#9p,!#9<:!&fd:3!';?;_!#9<:!&`0:!+8,8p+02!$Mh6P!#SU%!t25!#8z%P!#9L1F!t&5!sP&!&fq,3!&fqE!s$/S>!s'$4f:p+03`p+03_Q!&wQJ!s%-!,KKBS>5!#cW+>5!&UC$>6!&w3%!'<=+E!%sw+!/B+%S>7g0:6TS>8g0:8BS>9g0::0S>!u%$MQ>4Q16Q3:!#ce%!s5%=}Q!'2I:!s%$=wO1S>!,_j-3!#_A&!|,C`!|,LZ!#BVQZO4S>!$bq83!&rz:3_O4S>!%V,&!|@M!&d#C3!&d#:!}W-<!~=91!&W@:!+FO6!s?%BO4S>>!st4!|3$C!|3>R!|32!+k]5!sP&!&d#,3!&d#E!s$/S>?O3S>@f<!|p$p+03a!#lxB!#l{-!|H'!+JV2!s$3S>!&Cy,>!&Cy$S>BQ8V!'dP,4!#lg,!/AU$S>CQ1mg0:;^g0:=Lg0:?!|&$OQ>@Q16fH!|%'!&DL,!{LCa!#Bx%D!{OG[!{OR[O4S>E!sB9!&vH:3!&_pU3!&_pC3!&_p:!#9#,!$]55!{L$!&Z+:!+Iv6!s?%CO4S>!#7n3!{L%D!{L>S!{L2!#eW5!sP&!&_p,3!&_pG!s$,S>GO!%tg<KQ!#6+0!%SD327!#?D%!#q{&!yx=>0!ykG\!ykR\O4S>I!sB9!#=I:3!&`{U3!&`{C3!&`{:!#7S$J!tY8!$ct8p!%fC:p!+J88!s?%DO4S>!+dB3!y~%E!y~>T!y~2!&w'3!y~+!&a6,3!&a6I!s$/S>Lf>p+03dp+03c!%v%E!s84!'7lBS>!'C~,>!'C~$S>N!+zU&jQ4mg0:@hg0:BVg0:DDp+03QQ>!'C-,!{2F=^!{2G]!{2R]O4S>O!sB9!#Wk:3!&aOU3!&aOC3!&aO:3`O4S>!&DW8!#>?6!{2%!&\P:!+Mn6!s?%EO4S>!vx5!{2$F!{2>U!{22^!t,5!sP&!&ao,3!&aoI!s$/!%{T-3d!vW$!#S[6Yp+03jQ8`O2fA!t9%6!|L&pB012;f8!sK&i!w69!vr,!zUGy!zUG^!zUC!#Nb4!zB%!#Cg:3!&cVU3!&cVC3!&cV:3aO4S>R!tY8!#=56!zB%!&F_;M!s?;FO4S>!%'d8!+op7!zB'V!zB2!+{55!sP&!&cv,3!&cvI!s$1S>TO2S>Uf@!%$t&mO2S>V!#zp&E!yp%>TQ2vO!0nv$8!%&2$6Z!z@'S>W!sc&6ZO2S>XQ2<Q>UQ2vO2g03aSS>Y!sm0O6!t,54]!t,0!x,%!%'-/!y>%2!t'&4]O2Q!s~-4]!s~927!u,11mO3S>Z!u0'[Q>V!t}'7!sx127!sx91t!tx4e!tx5d!tx+1t!s~11t!s~:!/v%&!t}0!}#$e!#PJ$!%-50=y!t1,!#}]&!t60!sv'!t;8>!u;4]!x>,\!#4H+\Q>\!uL,\O2!sl'p+03h!sn$p+03KO6!tZ'>!tU2>!tP:L!tP4\!tP,]!tP,[Q>]!tP,[!tP4L!tP%J!tP,L!tP2L!y1:8!tP4[!tP,^!tP,ZQ>^!tP,Z!tP32!$RP%L!tP+28!ya28!{[:y!tP4!|d-_!tP,YQ>_!tP,YO2S>`!tS14y!tS%I!tS+4y!|02y!tS9:W!tS4Y!tS,a!tS,XQ>a!tS,XO2S>b!tS1:W!tS%H!tS+:W!tS1:W!tS9;4!tS4X!tS,c!tS,WQ>c!tS,WO2S>d!tS1;4!tS%G!tS+;4!tS1;4!zQ:`!tS4!%8:'S>e!tS,VQ>e!tS,VO2S>f!zT2`!$kw%!zT,`!zT2`!tS97S!tS4V!tS,g!tS,UQ>g!tS,UO2S>h!tS17S!tS%E!tS+7S!tS17S!v$:z!tS4U!tS,i!tS,TQ>i!tS,TO2S>j!v$2z!tS%D!v$,z!v$2zO3O6fPfHfJfKfBO!,f&%3d!#sZ$:N!s3$!'dC+!s+%OB!s40C!s40D!tz$!s+%E!s+$F!s+$G!s+$Hp+03W!uN%!tk$2p+02gp+02ffBO;i2J2W!0-P$Jf0O1Q2[Q=UO1!&_`1!#jO$^!#>m73WO4S>!&h,4!#X|/Y!#aJKS!#J$Q!$N_+!#}$4!#BQ$X!#BQUY!#BQC!'ru:3V!#A[9!'J%6!#BN$!#af+!#`p4!#B>$!$=w6Pp!%`O%!sz4!#Ai%K!$>81!$#{5!sP&]!#B;,]!#B%D!s$1S>lf5p+03[p!#98$!#i',>7Q>8Q>9Q!#hZ$HQ>l!#J+/!'}}13!'}}\9U!$jJCA!sH+!+jEFQ11Q>Z!+j++>mQ46Q!+j26!#:m%f!|n$!&Yz&6O3i2K2H!s4%K!w/%3!'~L-3!'~LZ!uaE!%CUE!&9f'=VO2!/am1!vhN!'~`$!$mHN!uk,>mQ1]Q=!-9#%]Q1m!s0+If5!/\N+!s8+3QO2f6O!0g/+f5O2Q1lf5!-gHD!wt+!s+$!+#T-!zv%T!z=$f2p+03!{n$!{9$8p+03:O8!xA&!&[x+!{-%!}03!#5I/Z!#5IKT!#xtC!$]3&>!'5<83!'|eU3Z!#59C!'|b:3W!#59:!'Ix:!'9N,!#f]4!#59$<!#59:=!#59=L!#PN13!t&5!sP&^!#59,!'|_C!s$1!#v#;KQ!$SL+p!#uO$!tL$!$8%5!y00[!y0LU!y0D!#X8'!$a083!'|%U!#~0,!y0;!'{~:3!$b|:!$RO6!y0%!$#++!#eg'!$cL4!xx%>!xx>M!xx2!}S4!xx+_!xx-!'{kC!s$3S>nf!ux$!v{$\Q!#t''!#si&F2g0:G`g0:INp+03JQ>nQ16f!#C;%!s4%!ug'!#zi4!y>0\!y>LV!y>D!#[J&>!$^{83!'}8U!$>^,!y>;!'}5:3!$`o:1!'I$:!$?Z,!#cs'=!&DU82?!y>>N!y>2!,`f5!sP&!'|},3!'|}E!s$1Q!,L%?=OO1S>o!#3B-!'>x&>!~/=!y31]!y3LW!#cKC!#I3&!#jp4!y3%!'w|U!$%;,!y3;!'wy:3!+L&;^!y3;!#tT+>!+,X9!y&7!yC$@!yC>O!yC2?!t&5!sP&!'wv,3!'wvC!s$5S>pf9p+03!$6k$Q!#q=3K<g0:Ljg0:NXp+03LQ>p!#q=6IQ>!sw$!#H4/_Q1!,IYA!zJ,S>q!#k+%e!#kQ$!$'Y$!#kQ$a!#`#'!{B->qp!$Mx,!#wc'!tb,OQ=}!u]'r!$H,%p+03`!'8uH!s/%aO!#tu;!0Pq,>s!&kH+[Q4u!v[%PFg0:R4g0:Sbp+03NQ>r!v[-P!u$42Q>?O!vfK=z!vO&!#~0&5<!,Lu%!#wg$!vY%c!vY'p!&]P$!sX$!+T+&!$3e'!#kq'!tZ+=|Q>!,kx'S>tO2S>uf=f8!#Wq/fQ>t!#i-$>WQ!#he%u!$dI$!#V}$!sG+!#XR1!s>$!#h`5`!#ff4_!#e[%u!#h`-!sf+!s~727O3Q!#hG+u!#hG-!sG+!s_7!#hG5b!t_5a!t_+!#hG,!sf+!s~8!#hG6>0!#h=1>D!t#,!#h=1!sl1!t18>O3Q!#cW3!#cJ'fp!|h$!#gs&!#au&u!#gs-!sn+!t-8LO3Q!#c23!#b}'!t-'L!#aP0u!#gQ-!sn+!wz88O3Q!#be3!#bX'!t-&!#g/&!#eZ&u!#g/-!sn+!z&8yO3Q!#b@3!#b3'!t-&!#fb&!#b3&u!#fb-!sn+!t-7:WO3Q!#as3!#af'!t-&!#f=&!#af&u!#f=-!sn+!t-7;4O3Q!#aN3!#aA'!t-&!#ep&!#aA&u!#ep-!sn+!xN8!#ep4T!#bn+v!tF,SQ>v!{r,S!#kq'!xp'!#em%C!xp,`!xp2`!tP9!#em5S!tP,w!tP,RQ>w!tP,R!tP3!#ej&B!tP+!#ej,!t8+!uz8!#ej4R!tP,x!tP,QQ>x!tP,Q!uz4!#eg%A!uz,z!uz2!#eg$MfEfGfHf?!#eg'_!#xm%y!#ej%_!#ej4Q!sC?!s40!#f/1i2L3Wn!#eK$Lf0O1i2M1si2N1en200112M01021112N1112?!s_$M!sy1i2O2M!%>n$Oi2P2H!#Ym$Pi2Q3HAG!s3$Qi2R4Wst!+s1$Ri2S2W!1U6$Si2T3Cp!#W~$Ti2U3Hai!s3$Ui2V3Hao!s3$Vi2W3C6!%:7$Wi2X3C7!t6%Xi2Y3C80!s3$Yi2Z3C8!st%Zi2[3Cp!s@%[!s+$Di2\1!$AZ$\i2]2H!sC%]!s+$Ci2^5ZRg1!s;%^i2_3ZRs!s3$_!s+$!vW-`2M!sM%`!sb%!s+$Q!s+$!+3z$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!to&!s+$\!s+$!td%!tH2!s-%!yt&0p!&`A$!#8U&p!&B:,!xi3D!s40BO=!s6A!s40@!sD2C!t$>!sB~!sB8!-LX&J!#nw,2J!{nB!-Q$&F!s[/F!+Tq,!v~$!,mM&!v~03!v~,!sk&A!sk/A!sk4!,z#%27!sf%0!wf2O!s+$!xZ%!yVq!zr4a3gv!|C%a!sA0Bi2b3gv!}z%b!s;%!u3&0p+01oQ1N!u3$!-b&'BO!w['`!t?-!u56i2c4ZRg9!s4$c!s+$Ui2d4ZRg!}[%d!s+$Vi2e4ZRg!+d=$e!s+$Wi2f4ZRg!t@%!1aV$Xi2g4ZRg!%w?$g!s+$Yi2h4ZRg!~z%!1`-$Zi2i4ZRg!#fz$!#3V$[i2j4ZRg!ux%j!s+$Di2k4ZRg!uq%ki2l4ZRg!~7%li2m3Hdl!s3$mi2n3ZR!t@%n!s+$_ODi2o3gv!sU%oOBi2p2gv!s4$p!v^%!0v;'PO3fvO6OBOCOCOCi2q3RdlpB012q!s+$m!'K&$n2011!'K$&1!'K$,\i2r3v!sY&r!sS712<!sS$212Ni2s3Rao!sS$s!s+$V!t-Et3v!sY&t!t-Eu3Rs!t[%ui2v3H!s3&v!t5Ew3v!sS&w!t5Ex3Rai!sS$!0cq$U!t-Ey3v!sY&y!t-C!s+$Qi2z3HS!|x%zi2{3Hm!{k%{i2|=reach_bounds'!s=$|i2}4TW!#:'%}!#NF4!1>t$hfgO2S>zfffeO6fdO3e!sQ4g0:UPQ!sJ/S>{eQ!s&&!u;$!#|8-!#|J$T!s+$[!s+$!$5k$Y!s+$!1QO$W!s+$S!s+$Ri2~2H!0eS$~!s+$!#|z%i303H!0Ds$30i313Hp!v^$31i323Hu!s@%2i335Hzimg!s5$3i343Hu!sO%4i354Ls1!sP%5i364Ls1!sB%6i373Ls9!s3$7i383Ls8!s3$8i393Ls7!s3$9i3:3Ls6!s3$:i3;3Ltp!s3$;i3<3Lg!s3%<i3=3Ls5!s3$=i3>3Ls4!s3$>i3?3Ls3!s3$?i3@3Ls!t^%@i3A3Ls!t]%Ai3B3La!s3%Bi3C3Ls!t%%Ci3D2Hh!s2$Di3E3!uF'Ei3F3!uE'Fi3G2!uD&Gi3H2!uC&Hi3I2!uB&Ii3J2!uA&Ji3K2!t~&Ki3L2!uL&Li3M2!uK&Mi3N2zc!s2$NpB012>i3O4left!s:$Oi3P3len!s3$Pi3Q2r!sS%Q!sS$Ii3R1!sp%Ri3S1u!s1$Si3T1!y4$3Ti3U2M!yF$3U!sY$8i3V1!}-$3Vi3W2Rb!s2$Wo").
Qed.
End FXG.
End S_U2B.

Module S_U2C.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.IK.IConj.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.ShapeAlg.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.SBase OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry.S_Loop S_Ret OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry S_Uw S_LeaveA S_Leave S_Inflate S_U2B.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

Definition L_TAIL : Z := 85664.    (* a worker 1.4: 0x14e40, lw a0,32(sp) once an inflate call returned Z_OK *)
Definition L_C1 : Z := 85580.      (* a worker 1.4: 0x14dec, call site 1 (mv a0,sp) *)
Definition L_C2 : Z := 85648.      (* a worker 1.4: 0x14e30, call site 2 (mv a0,sp) *)
Definition RA_C1 : Z := 85592.     (* [comment removed for export] *)
Definition RA_C2 : Z := 85660.     (* [comment removed for export] *)
Definition pc_site (site : bool) : Z := if site then L_C1 else L_C2.
Definition ra_site (site : bool) : Z := if site then RA_C1 else RA_C2.

Section U2.
Variables (u p q n gp tp s5 s6 s7 s8 s9 s10 s11 : Z) (fin : Z -> Z) (MD : Model) (T : TSet) (Mza : mem).
(* [comment removed for export] *)
Variable zc : Z.
Hypothesis Hh : m_halted MD = None.
Hypothesis Hfin : forall i, 0 <= i < n -> 0 <= fin i < 256.
Hypothesis Hu0 : zc + FRA <= u. Hypothesis Hzimg : DATA_LO + DATA_LEN <= zc. Hypothesis Hu1 : u + 208 <= 140737488355328. Hypothesis Hua : u mod 16 = 0.
Hypothesis Hp0 : 0 < p. Hypothesis Hp1 : p + STATE_SIZE <= zc. Hypothesis Hpa : p mod 16 = 0.
Hypothesis Hq1 : 1 <= q. Hypothesis Hn0 : 0 <= n. Hypothesis Hn1 : n < 67108864. Hypothesis Hqn : q + n <= zc.
Hypothesis Spq : ZSEP (p + STATE_SIZE <= q \/ q + n <= p).
Hypothesis Spob : ZSEP (p + STATE_SIZE <= BUF \/ BUF + 262144 <= p).
Hypothesis Sobq : ZSEP (BUF + 262144 <= q \/ q + n <= BUF).
Hypothesis Sprom : ZSEP (p + STATE_SIZE <= ROM_LO_ALL \/ ROMHI_S <= p).
Hypothesis Rgp : 0 <= gp < two64. Hypothesis Rtp : 0 <= tp < two64.
Hypothesis Rs5 : 0 <= s5 < two64. Hypothesis Rs6 : 0 <= s6 < two64. Hypothesis Rs7 : 0 <= s7 < two64. Hypothesis Rs8 : 0 <= s8 < two64.
Hypothesis Rs9 : 0 <= s9 < two64. Hypothesis Rs10 : 0 <= s10 < two64. Hypothesis Rs11 : 0 <= s11 < two64.
Hypothesis MEMCPY : memcpy_spec_s.
Hypothesis ADLER : adler32_spec_s.
Hypothesis A_HEAD : arm_stmt L_HEAD HEAD.
Hypothesis A_DICTID : arm_stmt L_DICTID DICTID.
Hypothesis A_DICT : arm_stmt L_DICT DICT.
Hypothesis A_TYPE : arm_stmt L_TYPE TYPE.
Hypothesis A_TYPEDO : arm_stmt L_TYPEDO TYPEDO.
Hypothesis A_STORED : arm_stmt L_STORED STORED.
Hypothesis A_COPY_ : arm_stmt L_COPY_ COPY_.
Hypothesis A_COPY : arm_stmt L_COPY COPY.
Hypothesis A_TABLE : arm_stmt L_TABLE TABLE.
Hypothesis A_LENLENS : arm_stmt L_LENLENS LENLENS.
Hypothesis A_CODELENS : arm_stmt L_CODELENS CODELENS.
Hypothesis A_LEN_ : arm_stmt L_LEN_ LEN_.
Hypothesis A_LEN : arm_stmt L_LEN LEN.
Hypothesis A_LENEXT : arm_stmt L_LENEXT LENEXT.
Hypothesis A_DIST : arm_stmt L_DIST DIST.
Hypothesis A_DISTEXT : arm_stmt L_DISTEXT DISTEXT.
Hypothesis A_MATCH : arm_stmt L_MATCH MATCH.
Hypothesis A_LIT : arm_stmt L_LIT LIT.
Hypothesis A_CHECK : arm_stmt_ob L_CHECK CHECK.
Hypothesis A_LENGTH : arm_stmt L_LENGTH LENGTH.

(* [comment removed for export] *)
Definition Kra (ra : Z) (k : positive) : Z :=
  if (k =? kRA)%positive then ra else if (k =? kSP)%positive then u
  else if (k =? kGP)%positive then gp else if (k =? kTP)%positive then tp
  else if (k =? kS0)%positive then u + 168 else if (k =? kS1)%positive then u + 160
  else if (k =? kS2)%positive then 4294967295 else if (k =? kS3)%positive then 0 else if (k =? kS4)%positive then 0
  else if (k =? kS5)%positive then s5
  else if (k =? kS6)%positive then s6 else if (k =? kS7)%positive then s7 else if (k =? kS8)%positive then s8
  else if (k =? kS9)%positive then s9 else if (k =? kS10)%positive then s10 else if (k =? kS11)%positive then s11
  else 0.
(* [comment removed for export] *)
Definition cxc (w cin cout W0 ra : Z) : ictx := ICX u p q n BUF 262144 w cin cout W0 (Kra ra) zc.
(* [comment removed for export] *)
Definition wok (w : Z) : Prop :=
  0 <= w /\ w + WIN_SIZE <= zc /\ w mod 16 = 0 /\
  ZSEP (w = 0 \/ (p + STATE_SIZE <= w \/ w + WIN_SIZE <= p)) /\ ZSEP (w = 0 \/ (w + WIN_SIZE <= q \/ q + n <= w)) /\
  ZSEP (w = 0 \/ (w + WIN_SIZE <= BUF \/ BUF + 262144 <= w)) /\ ZSEP (w = 0 \/ (w + WIN_SIZE <= ROM_LO_ALL \/ ROMHI_S <= w)).

Lemma ctx_ok_cxc : forall w cin cout W0 ra,
  wok w -> 0 <= cin <= n -> 0 <= cout <= 262144 -> (ra = RA_C1 \/ ra = RA_C2) ->
  ctx_ok ROMHI_S (cxc w cin cout W0 ra).
Proof.
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#'f}p%1p%2p%3p%4p%5p%6p'2g000]S10Q!s%-g0:W<f4O1g01E7S11g01MgS12g00DoS13f5O2S14Q11Q!s;$:US15f5g02RPS16O2S17p,2zcO2Q11g007<S18!t$$3>9S19f5g00EMS1:g00<nS1;Q!s%'g00>8S1<O1O1S1=O1S1>O1S1?O1S1@O2Q13O3!s|$5_jS1Ag00DUS1BQ!t/$f5!sF$S1CQ1BQ12Q15p,1pg00dWS1DO2S1Ef5O2!sA$7p,1pO2!s$$1!uC$A!s\$!sb+7p,1q!sS&5p,1qp,1nO2S1Ff5!s^@g0:XlS1G!sb'Q1GQ1:Q!u]-!s%C?!uv%HO1!s$%S1I!s1'O1S1JO1S1K!s2%LO1S1MO2S1N!te/!tb54]GS1O!tb$g01o\S1P!sW,!s-&2!wy$Q14Q12f5!uf%!s90Q1M!s8%!w8'4g0:ZOS1QO3!s8-\>S1RO3O2g01n;S1SQ1Pg0:]mS1Tf9f8f7f6f5O5O2pB1000!s+/f0!u$$3f7!tH&2Q15f8Q!yp%U!yp,!t>%Q19f8Q!y2/!us'!t\$8!y$&V!v$'Ef8!w^&U!xo:!sQ+U!xo-Ff8!sQ@Q!x]+N!sP/!sM5!wH%Q1P!sM,!wC2!uf$9!uf&W!uf79!uf=9!uf&X!uf,9!t@&W!uf:!sQ+W!uf09!sQ@!uf/9!uf3!sM/!uf,9!uf3!ud'3f9O2S1YQ12f9!z30!s9%!z348Q!z--8Q!z%%Q!y|$Q1Tf=f<f;f:f9!yw@5f;!w&$!w#7<!w#=<!w#&Z!w#,<!uY&5f<!w|&[!w1:!s[+[!w10<!sQ@!w1/<!w13!sM/!w1,<!w18!uT'=!uT==!uT&\!uT,=!uT+=!uT&]!uT:!s[+]!uT0=!sQ@!uT/=!uT3!sM/!uT,=!uT1!y],=O2S1^Q12f=!y]0!s9%!y]4<!y]/<!y]4Af@f?f>f=!y]=!vp'?!vp=@!vp&_!vp,@!vp+@!vp&`!vp:!s[+`!vp0@!sQ@!vp/@!vp3!sM/!vp,@!vp6!u:-A!u:&a!u:,A!u:+A!u:&b!u::!s[+b!u:0A!sQ@!u:/A!u:3!sM/!u:,A!u:/!y&,AO2S1cQ12fA!y&0!s9%!y&4@!y&/@!y&4EfDfCfBfA!y&=!vV-C!y$&!vS'C!vS+C!#4%%!vP8!sb$D!w:&d!se'5fD!w0&e!vg0D!sh6!s[+e!vg/D!vg3!sM/!vg,D!vg4!te-E!te&f!te,E!te&g!te0E!te6!s[+g!te/E!te3!sM/!te,!sM+!xL/EO2S1hQ12fE!xL0!s9%!xL4D!xL/D!xL4IfHfGfFfE!xLHG!xL05fG!xB'!u{,GO!xL:H!ve&i!se,H!ve&j!v:/H!v:3!sW+j!v:/H!v:2!t8-I!t8&k!t8,I!t8&l!t8/I!t83!sW+l!t8/I!uH0!wJ$IO2S1mQ12fI!wJ0!s9%!wJ4H!wJ/H!wJ4MfLfKfJfI!wJHK!wJ2K!uQ$!uN/K!uN3!s^$L!s^2L!s^&!u_,L!u_5LO2S1nQ12fL!u_0!s9%!u_4K!u_/K!u_&g02Pm!s:%!#J2Q!s%~!s%$L!#K$+!#K-&o!s93!s$=S1pO!sMHqg02LF!ur'<O1O1!s3$HO1O2O3g0567S1r!w<'5p,2zc!sH$IO1S1s!|p$uO2S1t!sJ-1u!vl2g00=SS1u!s4$u!t7&S1vO1S1wO1S1x!ta,yO2!sd$pO1S1zO2S1{Q11g01TJS1|Q13!#7N$S1}!t@/p!t@1u!vr7u!tJ/~!s,$20!v662S21!#E^%S2!#55':!sa$!#3W$S23!zG+!#Q>%2!#T1$|p,1n!sS$oO1S25O2S26!sR'F!s|+7!sS%Q13!z67u!s%'!s25;Q!vT$28O1S29!u36!s$+S2:O2S2;!u61!{~$S2<!s<'M!s7&=!vk+Q2:!s:&>!xJ&2?!}+,QO2S2@!sS+fQ!t#$J!vT%A!uV+B!sX,PO2S2C!s6%fP!vL'D!sG,OO2S2E!sG&O!tJ&F!v?':Q1KO1S2!#TcLu!#T`%!v7=HO2S2I!tP&2HQ!vH%J!s7+!u=+K!s9$8Q10p,1u!v,$3S2L!s<+g02:KS2MfMg00<P!tM$!yv%2NO2fMO3S2O!sT$!uc'!uS$PQ1|fMQ!y`%!vp$R!sK/p,2gpO2S2S!yf$2gp!sQ&TO2S2U!sQ2t!sQ$V!sQ%t!sQ'WO2S2X!sQ/!}P8!yn/!u/&YO1S2ZO1S2[!vP,\O2S2]O2S2^Q1|Q2]!t5&_O2S2`!t5D;Q!sx%a!sx,bO2S2!w'$d!sx$c!sx&eO2S2f!sx1:!{m-!s%q~O1!s$]S2gO2S2h!u6$g!u6&iO2S2j!u613O2S2k!~N'!sM$lO2S2mQ11Q!s+%!x?-s5O2S2n!x?%s5!sW&oO2S2p!sQ36O2S2q!sQ&6!sQ&rO2S2s!sQ37O2S2t!sQ&7!sQ&!~=$v!sQ38O2S2w!sQ&8!sQ&xO2S2y!sQ39O2S2z!sQ&9!sQ&{O2S2|!sQ13s10O2S2}!sR$3s10!sS&~O2S30!sP11O2S31!sP'1!sP%32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3W!#@%%!#UL+!|1%!#Q\&S3X!sC2p!sC/Y!s@+fQ!s>/ZO2S3[O2S3\!se$BQ12Q21!#Fr-!#;r%3]O2S3^!sL/Q2:!sK%2>!#Lg&S3_!sH->!sn/!sT$O2S3`!sH/g02M@S3a!uD%s!#BO$!#>A/~O1S3bO2S3c!#6d$3dO2S3e!tX1!#DN%2H!tX,f!sH'8Q10fQ!uh&g!s[+fQ!sZ&A!#Nu+S3h!s\&!sO,A!#Ix/!wm$i!sR%j!sR5!v2-fQ!sz'k!sK4!t}+!sK,lO2S3mO2S3nO2S3oO2S3!w?$!zw$rO2S3sO2S3tO2S3uQ1rQ1tQ3Wp,3Hu0!s5${Q3V!s5$1!s5$}Q3Up,3Hp!sD$22Q3T!s5$!sD$23Q3Sp,3Hq!s5%4Q3Rp,3Hn!sS%6Q3Q!s5$!sD%7Q3P!sS$n!s5$;Q3Og02XgS3vg02YGS3wO1g001;S3xQ!s3%2^WS3yQ10!s3$_5S3z!s3'cIS3{g02`7S3|!s;'`bS3}g02aAS3~Q3~g02aaS40g02cmS41!#;r$ebS42!{0$3O2S43g02gjS44Q!s<%!y7$45O4g02fES46O7g02iXQ!t6&Q40O2S47g02j:f0f2g02jlS48g02kFS49g02kfS4!x3$8Q!s6$lFf0f2O2Q4:O3dg02m!tO&f1O3O4S4;i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2;f0i237__arith!s<$3!vx$<Q3NQ3v!va$Q!vi&Q!vd&Q!v_&Q3{!uE+3}Q!vK$Q40Q!vA$!u~&!#C1%O2g02e;S4<!s>'MO2S4=O4Q46O7Q47Q4;!u+%!tx%!to'<f0!td-=Q3M!tdb=Q4<Q!tGF=!tG0?Q3LQ!#ts%2WgQ3wg02Z3g02Z_S4>!s>%[HS4?!s1%\1S4@Q4@g02\PS4AO1O1O2Q!sP$Q!sK$Q4@Q!s>$2!s6'AO2O3O3g02\oO2!u]'O3S4BQ!{3,][!t0%^9S4CQ1!y#$f!u{+O4S4DQ!{G,_SS4E!v,8!vD?g02gGS4F!x51;!s%IuQ1>!#?RA4GO2!t#W!#LP7!t#0HO2O3S4IQ4<g02dXS4J!t4$!#DA%2S4K!xh&S4Lg02feS4MQ3~O1Q!vFVQ!vA&K!uC'sO2S4NO3!yz$!tH%<O2S4O!tC+PQ!t>'!t#G5Q4=O3S4Q!sw$!sl'O8O8!zw;i244__x1pB0124i254__x2!s4$5!{#%!#:t$Q4GQ4HO2S4Rf!v6$S!s>%f2!u<$!s:%T!#96%2!#X~3124!s+$5f0p,2zc!#Jq$5Hzimg!#8W$O4S4U!|P-@Q3KfI!s1$BQ3JfE!s1$CQ3Ip-!te$!~53!{D%!tV$V!~:+!wk9g02bAS4W!x/V3!vx0S4Xg02beS4Y!s[7f3O6S4ZO7!x3+4X!wQ=!wI'64__p!wW%6S4[!ue&!#DR&f0O2S4\f1!#=o%3f1!w4-!w-'6S4]f0Q12fQ!#Q+$fQf4O3!v~-DQ3H!t%'!vk6D!vaBQ!v\:!v#:4O6S4^!vzBO!vz$!}#,_!vW/_!vWC!zr%!vU%!uO,11f2Q12f!y0$!vQ$f1!z^0!zX+!vV%f0Q2@p,1n!vO$4!vO-EQ3GQ4[Q!vw'PQ1MO2fPf3!vv0FQ3F!z`;V!vs[Z!vXH!#:C&S4`!vX/`!vXH!vR+1f1!vO$!#a|'2f!#Y0$!y{5f0Q2C!ux4IQ3E!#>If2GO2Q!#AW+HO2S4a!#<vCI!#<v/JQ3D!tZba!vz$5!tGDJ!tG0KQ3C!xrY!t\AI!#4-/!#8kIa!#8]1!x}A!xt$2Q4Rf0!#Ic'!#3j1!#7l'!#7h$O2!up-LQ3B!upB!{3Bg05:M!u[/!t|D8Q10f0f0O3!tn,1uO1!te-OQ3!#k<,M!#[Q3!#[T-!#bY,!#ZU,4b!#?$6cO3S4d!s}6u!s}-!s5$!sf9eO3S4f!#RD%2MfNQ2NO2fNO3f!#Rt%fNQ!t4%gg03=>S4h!vE$c!up+Q2Mf0!s]%0O3i272ra!v;$7S4iQ4!sI$4cO2fOf0O6i281H!sE$8f0O!t2-!tX$jQ!t,&eQ!sb,e!sb'!s],n20010!s#$211000!s'$!w0$RQ3@!s/$PQ2QQ1BQ4dQ4f!#:K%NO2f1Q4gQ!u</4\!t}'k!}cb!#=5$2!uh'!}kC!tb$!v:%!}s&!u^3Q!v00!tmoe!tmLe!tm=!wM;!w;+|fNQ1q!w;71|f!#\u%4l!wE'mQ48g0:_]g0:`CO2S4n!v/AmQ!sH5!tb+1!tb/O4!y&$UQ3?!s/$SQ2T!#<='2Tp,2gpp,3Rgp!#9C&!#<4~!#<4:!#9d&!v6%o!#<?'p!#<?-p!#<?HS4q!#<B-4lO2Q1|f!#``$!#C86rf0Q2S!v$6!vZ&XQ3>!s/$VQ2W!vZ,Wp,2t!sX$t!sX+Q4qQ!sv%V!sD6!sv&`Q3=!s/$^Q2_!tv$0Q!#PJ+!#D2FLQ!#L|A!#L-K!|$%F!wN'!#>1$\!#N\$s!#L6E!w?-!#K~&4SQ!#KX$13!#Ko$!sv$!#K`;Q!#KE+!#=Mt!uO11yO2O!~j-1z!~j+S4t!vPJs!zl$o!#=kP15f!tM%!tB$S4uQ1|Q15f1!v;$!zX4!#<6$!#`%$O2S4v!yV0fQ3<!s/$dQ2e!yV~!yV\b!yV%w!yVkb!yV~!xfLw!xfT!xT/b!xT6Q!xF2jQ3;!s/$hQ2i!#;8l2gO2S4x!#GoCh!#Go'!tIax!vG0!t>=i!t>'!uu&mQ3:!s/$kQ2l!uuh3!tRDk!ujj3!ujJl!uj,S4y!um'9Q!s2&pQ38!s/$nQ2o!#9`+op,2s5p,3Rs5!#9`4n!sD6!vq&sQ37!s/$qQ2r!sv,rp,2s6!sX$6!sv5q!sD6!sv&vQ36!s/$tQ2u!sv,up,2s7!sX$7!sv5t!sD6!sv&yQ35!s/$wQ2x!sv,xp,2s8!sX$8!sv5w!sD6!sv&|Q3!s/%zQ2{!sv,{p,2s9!sX$9!sv5z!sD6!sv%30Q3!#L4$}Q2~!sv,~!#yC$p,4Rs10!sx5}!sF8!sz&1Q32!sq+32!#yd$!sQ%1!sq431!sF8O4!s$m!tc$\Q3t!s/$XQ3[p,3Hua!s5$YQ3Zp,3HpafA!sS+^Q3sp,3Spq!s5$_Q3rp,4Spob!s6$`Q3qp,4Sob!sF%eQ3p!#[_+!#:G{g04@\!#>aUQ!#hR$hQ!#:b&NO!#3>+^!#:\L!#ES$!u_-!#:e$!#zU%Q3a!#f1%O2f4!#:l<!#[#'3d!#f/:5!y:&1rQ3fQ3op,5Sprom!s7$hQ3nf=!s1$jQ3mf9!s1$kQ3lf5f!xn:!#~d$!$;S${!s+$}Q11Q!$9=$!$9+$!$8x$!$8d$!$8W$!$7K$!$7;$!$70$!$6q$!$6g$!$6K$!$6A$!$66$!$6+$!$5z$!$4v$!$4k$!$4^,Q49!$gd$`iS4zQ1!$;?$!#m'+fM!sH%Q!sC/!$;d%2p,1u!sE6=O2!$4<$!sA42Y!sA$tp!s{9=O1S4{O2Q2]!sb6ZO2Q2c!s`84{O1S4|O2Q2g!s`6aO!#Pk$!s?4[!s?:!#pa%YO1S4}O1S4~!u-$s5!tL9}O1S50!sI%6!st828O1S5!vQ$2s7!tX69!sA%8!sd6x!sA%9!vR9wO1S52O!#5&$0!t$60!sB&1Q13n!#SG'0000!s4Z1!s4f1!slh!s44!$<h$!{C,2!z|/;!xJ,!{A5;!vp,!{A7!sE'!{A6!sA&!{A7!sA&!{95!sZ'!{94!sX'!{14!sX'!{14!s?'[!s?:!zy7!sA&!zq7!sA'!zi6!t8'!zi6!v='!zi6!sw'!za7!sx'!za~!za~!zaYS53Q2NO2Q5!$bU&!$>=&53O2Q1|Q5!$>:$O2!sD0!vT,=!{%:=!z|<=!zw8=!zr8=!zm6=!zh6=!zc6=!z^6=!zY6=!zT8=!zO8=!zJ8=!zE8=!z@8=!z;9=!z6~!z6~!z6]4!yu&4!yu@2Y!yu92Y!yu;2Y!yu72Y!yu72Y!yu52Y!yu52Y!yu52Y!yu52Y!yu52Y!yu72Y!yu72Y!yu72Y!yu72Y!yu72Y!yu82Y!yu~!yu~!yu]5!yu&5!yu@4{!yu94{!yu;4{!yu74{!yu74{!yu54{!yu54{!yu54{!yu54{!yu54{!yu74{!yu74{!yu74{!yu74{!yu74{!yu84{!yuh1!yu~!yur6!yu&6!#4l@Z!#4l9Z!#4l;Z!#4l7Z!#4l7Z!#4l5Z!#4l5Z!#4l5Z!#4l5Z!#4l5Z!#4l7Z!#4l7Z!#4l7Z!#4l7Z!#4l7Z!#4l8Z!yu~!yu~!yu]7!yu&7!#4l@|!#4l9|!#4l;|!#4l7|!#4l7|!#4l5|!#4l5|!#4l5|!#4l5|!#4l5|!#4l7|!#4l7|!#4l7|!#4l7|!#4l7|!#4l8|!yu~!yu~!yu]8!yu&8!#4l@a!#4l9a!#4l;a!#4l7a!#4l7a!#4l5a!#4l5a!#4l5a!#4l5a!#4l5a!#4l7a!#4l7a!#4l7a!#4l7a!#4l7a!#4l8a!yu~!yu~!yu]9!yu&9!yuA[!yu:[!yu<[!yu8[!yu8[!yu6[!yu6[!yu6[!yu6[!yu6[!yu8[!yu8[!yu8[!yu8[!yu8[!yu9[!yu~!yu~!yu]:!yu&:!#;c@~!#;c9~!#;c;~!#;c7~!#;c7~!#;c5~!#;c5~!#;c5~!#;c5~!#;c5~!#;c7~!#;c7~!#;c7~!#;c7~!#;c7~!#;c8~!yu~!yu~!yu];!yu&;!yu@50!yu950!yu;50!yu750!yu750!yu550!yu550!yu550!yu550!yu550!yu750!yu750!yu750!yu750!yu750!yu850!yu~!yu~!yu]<!yu&<!yuA!#m095!#m';5!#l~75!#ly75!#lt55!#lo55!#lj55!#le55!#l`55!#l[75!#lV75!#lQ75!#lL75!#lG75!#lB851!yu~!yu~!yu]=!yu&=!#BZ@9!#BZ99!#BZ;9!#BZ79!#BZ79!#BZ59!#BZ59!#BZ59!#BZ59!#BZ59!#BZ79!#BZ79!#BZ79!#BZ79!#BZ79!#BZ89!yu~!yu~!yu]>!yu&>!#rs@x!#rs9x!#rs;x!#rs7x!#rs7x!#rs5x!#rs5x!#rs5x!#rs5x!#rs5x!#rs7x!#rs7x!#rs7x!#rs7x!#rs7x!#rs8x!yu~!yu~!yu]?!yu&?!#;c@2!#;c92!#;c;2!#;c72!#;c72!#;c52!#;c52!#;c52!#;c52!#;c52!#;c72!#;c72!#;c72!#;c72!#;c72!#;c82!yu~!yu~!yu]@!yu&@!yu/!#9N1!#IN92!#IN;2!#IN72!#IN72!#IN52!#IN52!#IN52!#IN52!#IN52!#IN72!#IN72!#IN72!#IN72!#IN72!#IN82!#IN~!#IN~!#IN[A!yr&A!yr&!s$mQ3uO2e!#5a&!$BC~!$BCNQ4zg0097S5Bg02:iS5C!#741BQ5B!|;35Bg00>]S5D!|@4!sA$AYS5E!|E4!sA$GIS5F!#7>2Bg02<GS5G!#7C2Bg00EkS5H!#7H2Bg02=eS5I!#792Bg02?CS5J!s?7@aS5K!|c4!t4$JES5L!|h4!sA$KcS5M!|m4!sw$B?S5N!|r4!sA$C]S5O!|w4!sA$E;S5P!||5!sB$FZS5Q!}%e!s4i!}%~!}%'p!$AT=5CQ!zM4C!zM7CQ!zH7CQ!zC7CQ!z>5CQ!z95CQ!z45CQ!z/5CQ!z&5CQ!y}7CQ!yx7CQ!ys7CQ!yn7CQ!yi7CQ!yd8CQ!y_~!y_~!y_ZS5R!$@R%R!$@R2R!#7{%R!#Ef@D!z+5D!z+7D!z+8D!z+8D!z+6D!z+6D!z+6D!z+6D!z+6D!z+8D!z+8D!z+8D!z+8D!z+8D!z+9D!z+~!z+~!z+]S!yk&S!ykAE!yk5E!yk7E!yk8E!yk8E!yk6E!yk6E!yk6E!yk6E!yk6E!yk8E!yk8E!yk8E!yk8E!yk8E!yk9E!yk~!yk~!yk]T!yk&T!ykAF!yk5F!yk7F!yk8F!yk8F!yk6F!yk6F!yk6F!yk6F!yk6F!yk8F!yk8F!yk8F!yk8F!yk8F!yk9F!yk~!yk~!yk]U!yk&U!ykAG!yk5G!yk7G!yk8G!yk8G!yk6G!yk6G!yk6G!yk6G!yk6G!yk8G!yk8G!yk8G!yk8G!yk8G!yk9G!yk~!yk~!yk]V!yk&V!ykAH!yk5H!yk7H!yk8H!yk8H!yk6H!yk6H!yk6H!yk6H!yk6H!yk8H!yk8H!yk8H!yk8H!yk8H!yk9H!yk~!yk~!yk]W!yk&W!ykAI!yk5I!yk7I!yk8I!yk8I!yk6I!yk6I!yk6I!yk6I!yk6I!yk8I!yk8I!yk8I!yk8I!yk8I!yk9I!yk~!yk~!yk]X!yk&X!ykAJ!yk5J!yk7J!yk8J!yk8J!yk6J!yk6J!yk6J!yk6J!yk6J!yk8J!yk8J!yk8J!yk8J!yk8J!yk9J!yk~!yk~!yk]Y!yk&Y!ykAK!yk5K!yk7K!yk8K!yk8K!yk6K!yk6K!yk6K!yk6K!yk6K!yk8K!yk8K!yk8K!yk8K!yk8K!yk9K!yk~!yk~!yk]Z!yk&Z!ykAL!yk5L!yk7L!yk8L!yk8L!yk6L!yk6L!yk6L!yk6L!yk6L!yk8L!yk8L!yk8L!yk8L!yk8L!yk9L!yk~!yk~!yk][!yk&[!ykAM!yk5M!yk7M!yk8M!yk8M!yk6M!yk6M!yk6M!yk6M!yk6M!yk8M!yk8M!yk8M!yk8M!yk8M!yk9M!yk~!yk~!yk]\!yk&\!ykAN!yk5N!yk7N!yk8N!yk8N!yk6N!yk6N!yk6N!yk6N!yk6N!yk8N!yk8N!yk8N!yk8N!yk8N!yk9N!yk~!yk~!yk]]!yk&]!ykAO!yk5O!yk7O!yk8O!yk8O!yk6O!yk6O!yk6O!yk6O!yk6O!yk8O!yk8O!yk8O!yk8O!yk8O!yk9O!yk~!yk~!yk]^!yk&^!ykAP!yk5P!yk7P!yk8P!yk8P!yk6P!yk6P!yk6P!yk6P!yk6P!yk8P!yk8P!yk8P!yk8P!yk8P!yk9P!yk~!yk~!yk]_!yk&_!$?$<5Q!yh5Q!yh7Q!yh8Q!yh8Q!yh6Q!yh6Q!yh6Q!yh6Q!yh6Q!yh8Q!yh8Q!yh8Q!yh8Q!yh8Q!yh9Q!yh~!yh~!yh]`!yh&`!$>vIS5a!sKE!s$'!$>y0!&o1'g06KLS5b!zQ%!{+&!$?9,12Q1E!'3Z,!$?C:!&`i%G!sL&!$?K,12Q1N!t',!&jZ16O2S5c!t//!$?h91|Q1OQ1PO2S5d!si'P!t@+!s4$!sm'!v6P11Q!&\,-1E!&Y#%3]!t$&!s=&!&wl,!&Yh&!sE-N!&[s/1G!sE3Q!&[k%5b!s@%2Q3c!sM5E!&xA,!t32!&Yw'1E!&[A&5c!&[A+!sL3!sB$!u=$i!sE9!&z3-!&Zd%!sH4!&yu+QO!v_<!yj0g025ig0:aHp!&mF$pp!'E@%Q1GQ1MfQfPfOfNg002;!~J+f0!#5~$N!s80!#5}2f0!#5|5f0!#5{5f0!#5z3f0!#5y3f0!#5x3f0!#5w3f0!#5v3f0!#5u5f0!#5t5f0!#5s5f0!#5r5f0!#5q5f0!#5p6f0!#5o~!#5o~!#5oXi291kpB0129!~?%<S5eO1S5f!|\$g00;2Q!s8%gO!~k+5Q5g!&%[+!#3H&3g00Hg!sT&h!sT0hQ1DO2S5iQ5f!s?,!&\x$g010f!s\&j!sC,3g012D!s>&k!t4+5kQ25!t&0jQ5kO2S5l!t&,!t[&f<!se&m!tB50g[!sC&n!sC+5nQ1M!t&0mQ5nO2S5oQ!uu/3g00i;!se&p!sW0p!#6t%q!u_03g027H!sW&r!t>,rQ!uP+!sL&8i!sL&s!sL,sQ!tr'!#7C-!uK/P!t<,8Q10g00@;S5tQ5e!~H$Q5g!$I81!sB&CO2S5u!$Bt%u!$Bt2uO!#;y$u!#IP6!sh&!xD$v!sO&v!sO>EO2S5w!sO&w!sO>FO2S5x!sO&x!sO>GO2S5y!sO&y!sO>HO2S5z!sO&z!sO>IO2S5{!sO&{!sO>JO2S5|!sO&|!sO>KO2S5}!sO&}!sO>LO2S5~!sO&~!sO>MO2S60!sO%60!sO>NO2S61!sO&1!sO>OO2S62!sO&2!sO>PO2S6!%bM%63!#Hh3!sL&QO2S6!%[|%64!#BLI!s$M!tg'!{0$19Q5g!'Gv1!s?+h!s?/!s<+!&uR,!su+!#=&$iQ!#4,$2Q5lQ5h!sD5m!sD&o!sD5o!sb0m!sD43aQ5g!#@-,!#6@$3bO2!sT5i!#>Z,!t82!u<$5p!&t^$65!tj-p!tL&q!sX&!sZ+!sL,q!tr0p!sL=!u^-!sL+!sI1!to/!'El&!s$6e!'=A+!#@%%fMO5O2ei2:4TW6!&[C$:!sL,!sJ&fL!sL&;3H!&N#%;i2<5Hcout!s5$<i2=4Hcin!s4$=i2>2W7!s2$>i2?2W!&GS$?f1f0O2!&GU,12!#;C%!sF$8i2@2W!%~N$@!sR+1!sR;A2W!&#$$A!sREB2W3!s2$B!sREC2W!&$-$C!sRED2W!&c?$D!sRC!s+$7i2E2W!s8%Ei2F4!v`+Fi2G3!v_'Gi2H1w!s1$Ho").
Qed.

(* [comment removed for export] *)
Definition u2regs (R : tree Z) : Prop :=
  zget R kSP = u /\ zget R kS0 = u + 168 /\ zget R kS1 = u + 160 /\ zget R kS2 = 4294967295 /\ zget R kS3 = 0 /\ zget R kS4 = 0 /\
  zget R kS5 = s5 /\ zget R kGP = gp /\ zget R kTP = tp /\
  zget R kS6 = s6 /\ zget R kS7 = s7 /\ zget R kS8 = s8 /\ zget R kS9 = s9 /\ zget R kS10 = s10 /\ zget R kS11 = s11.

(* [comment removed for export] *)
Definition fp_u2 (w : Z) : list (Z * Z) :=
  [(u + -1024, 1136); (u + 160, 8); (u + 168, 8); (p, STATE_SIZE); (BUF, 262144); (w, if w =? 0 then 0 else WIN_SIZE)].

(* [comment removed for export] *)
Definition Wv (st : ist) : Z := 8 * (n - t_cin st) + t_bits st + (262144 - t_cout st).
Definition M2v (st : ist) : Z := Wv st * 134217728 + (n - t_cin st).

(* [comment removed for export] *)
(* [comment removed for export] *)
Variable wph : Z.
Hypothesis Hwph : wok wph.

Definition KZE2 : Prop := forall (R : tree Z) (M : mem),
  zget R kA4 = A_ZCFREE -> zget R kA1 = p -> zget R kA0 = 0 -> zget R kS0 = u -> zget R kSP = u + -16 ->
  zget R kGP = gp -> zget R kTP = tp -> zget R kS5 = s5 ->
  zget R kS6 = s6 -> zget R kS7 = s7 -> zget R kS8 = s8 -> zget R kS9 = s9 -> zget R kS10 = s10 -> zget R kS11 = s11 ->
  mem_u64 R_segs M (u + -8) RA2 -> mem_u64 R_segs M (u + 56) p -> mem_u64 R_segs M (u + 72) A_ZCFREE -> mem_u64 R_segs M (u + 80) 0 ->
  wph = 0 -> mpostL R_segs Mza M (fp_u2 wph) ->
  realizes R_segs (zcfg R_segs T_ZE2 (zupd R []) M MD) T.
Definition KZE1 : Prop := forall (R : tree Z) (M : mem),
  zget R kA4 = A_ZCFREE -> zget R kA1 = wph -> zget R kA0 = 0 -> zget R kS0 = u -> zget R kSP = u + -16 ->
  zget R kGP = gp -> zget R kTP = tp -> zget R kS5 = s5 ->
  zget R kS6 = s6 -> zget R kS7 = s7 -> zget R kS8 = s8 -> zget R kS9 = s9 -> zget R kS10 = s10 -> zget R kS11 = s11 ->
  mem_u64 R_segs M (u + -8) RA2 -> mem_u64 R_segs M (u + 56) p -> mem_u64 R_segs M (u + 72) A_ZCFREE -> mem_u64 R_segs M (u + 80) 0 ->
  wph <> 0 -> mpostL R_segs Mza M (fp_u2 wph) ->
  realizes R_segs (zcfg R_segs T_ZE1 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KZW : Prop := forall (R : tree Z) (M : mem) (cin0 cout0 W0 ra : Z) (st : ist) (rv : Z) (lf cf : Z -> Z),
  let cx := cxc 0 cin0 cout0 W0 ra in
  (ra = RA_C1 \/ ra = RA_C2) -> 0 <= cin0 <= n -> 0 <= cout0 <= 262144 ->
  sinv cx st lf cf -> cout0 < t_cout st -> t_mode st <= DONE ->
  zget R kA3 = A_ZCALLOC -> zget R kA0 = 0 -> zget R kA1 = WIN_SIZE -> zget R kA2 = 1 ->
  zget R kS0 = BUF + t_cout st -> zget R kS1 = t_out st - (262144 - t_cout st) -> zget R kS2 = 1 -> zget R kS3 = p ->
  zget R kS4 = BUF + t_cout st ->
  zget R kSP = u + -288 -> zget R kGP = gp -> zget R kTP = tp ->
  zget R kS6 = 16209 -> zget R kS7 = t_out st -> zget R kS8 = t_hold st -> zget R kS9 = n - t_cin st ->
  zget R kS11 = q + t_cin st ->
  (* unpatched: updatewindow's frame holds ra and inflate's s0 .. s4 (p, bits, rv, left, put) *)
  mem_u64 R_segs M (u + -248) L_UW_RET -> mem_u64 R_segs M (u + -256) p ->
  mem_u64 R_segs M (u + -264) (t_bits st) -> mem_u64 R_segs M (u + -272) rv ->
  mem_u64 R_segs M (u + -280) (262144 - t_cout st) -> mem_u64 R_segs M (u + -288) (BUF + t_cout st) ->
  s_std cx fin M -> st_at R_segs cx st M -> strm_at R_segs cx st M ->
  mem_arr 2 R_segs M (p + 168) N_LENS lf -> mem_arr 4 R_segs M (p + 1384) N_CODES cf ->
  wph = 0 -> mpostL R_segs Mza M (fp_u2 0) ->
  realizes R_segs (zcfg R_segs T_ZW (zupd R []) M MD) T.
Hypothesis HZE2 : KZE2.
Hypothesis HZE1 : KZE1.
Hypothesis HZW : KZW.

(* [comment removed for export] *)
Definition PCALL (B : Z) : Prop := forall (site : bool) (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
  let cx := cxc wph (t_cin st) (t_cout st) (Wv st) (ra_site site) in
  ainv cx st lf cf -> M2v st < B ->
  u2regs R -> e_mem cx fin st lf cf M -> mpostL R_segs Mza M (fp_u2 wph) ->
  realizes R_segs (zcfg R_segs (pc_site site) (zupd R []) M MD) T.

Local Ltac open_u2 :=
  unfold ZSEP in Spq, Spob, Sobq, Sprom;
  zkeysb; unfold L_TAIL, L_C1, L_C2, RA_C1, RA_C2, L_EXIT, L_INFLATE, T_ZE1, T_ZE2, T_ZW, RA2 in *;
  cbv [STATE_SIZE FRA WIN_SIZE ROM_LO_ALL A_ZCALLOC A_ZCFREE BUF DATA_LO DATA_LEN] in *;
  pose proof two64_eq as TW64.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma u2_tail_s : forall R M st lf cf (ra : Z),
  let cx := cxc wph (t_cin st) (t_cout st) (Wv st) ra in
  ainv cx st lf cf -> u2regs R -> e_mem cx fin st lf cf M ->
  (forall (site : bool) R' M',
     u2regs R' -> e_mem cx fin st lf cf M' -> mpostL R_segs M M' [(u + 8, 4); (u + 32, 4)] ->
     realizes R_segs (zcfg R_segs (pc_site site) (zupd R' []) M' MD) T) ->
  realizes R_segs (zcfg R_segs L_TAIL (zupd R []) M MD) T.
Proof.
  intros R M st lf cf ra cx AI RE EM K. subst cx.
  pose proof AI as AI'. dand AI' as (RNG_ & _ & _). unfold RNG in RNG_. unfold cxc in RNG_. icx_cbn.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  icx_cbn. destr_conj RNG_.
  unfold u2regs in RE. destr_conj RE. open_u2. unfold pc_site, L_C1, L_C2 in K.
  pose proof EM as EM'. open_emem EM'. clear ROM Wp Wob Ww CST HK Hin SAT Hlens Hcodes.
  unfold cxc in Wstk. unfold strm_at, cxc in STRM. icx_cbn. cbv [BUF] in STRM. dand STRM as (S8 & S16 & S32 & S40 & S80 & S88).
  pose proof (mpostL_stable R_segs M [(u + 8, 4); (u + 32, 4)] ltac:(ranges_ok_tac)) as HST.
  assert (HAG : framed (fun X => mpostL R_segs M X [(u + 8, 4); (u + 32, 4)]) M) by (apply mpostL_refl).
  (* [comment removed for export] *)
  Local Ltac fin_tail K site EM HAG :=
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ => apply (K site R' Mx) end;
    [ unfold u2regs; zkeys; split_conj; zreg
    | first [ exact EM
            | repeat match goal with H : mem_wr R_segs _ _ _ |- _ => clear H end;
              lazymatch goal with |- e_mem _ _ _ _ _ ?Mx =>
                  match goal with HP : framed _ Mx |- _ =>
                    pose proof EM as EM2; unfold cxc in EM2; open_emem EM2; icx_cbn; cbv [BUF] in *;
                    let HP' := fresh in pose proof HP as HP'; unfold framed in HP'; zreattachL HP';
                    unfold e_mem, strm_at, cxc; icx_cbn; cbv [BUF]; split_conj;
                    first [ assumption
                          | match goal with H : mem_u32 R_segs ?My ?a ?v |- mem_u32 R_segs ?My ?a ?v' => replace v' with v by lia_std; exact H end
                          | match goal with |- ?G => idtac "TAILSIDE" G end ] end end
            | match goal with |- ?G => idtac "TAILSIDE2" G end ]
    | first [exact HAG | match goal with |- ?G => idtac "TAILSIDE3" G end ] ].
  tstep1 Rfd.                         (* [comment removed for export] *)
  destruct (Z.eq_dec cout 262144) as [Eo | Eo].
  - (* [comment removed for export] *)
    zbr Rfd false.                    (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    zbr Rfd true.                     (* [comment removed for export] *)
    tstep1 Rfd.                       (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    tstep1 Rfd.                       (* [comment removed for export] *)
    destruct (Z.eq_dec cin n) as [Ei | Ei].
    + zbr Rfd false.                  (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      zbr Rfd true.                   (* [comment removed for export] *)
      tstep1 Rfd.                     (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      fin_tail K false EM HAG.
    + zbr Rfd true.                   (* [comment removed for export] *)
      fin_tail K true EM HAG.
  - (* [comment removed for export] *)
    zbr Rfd true.                     (* [comment removed for export] *)
    tstep1 Rfd.                       (* [comment removed for export] *)
    destruct (Z.eq_dec cin n) as [Ei | Ei].
    + zbr Rfd true.                   (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      zbr Rfd true.                   (* [comment removed for export] *)
      tstep1 Rfd.                     (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      fin_tail K false EM HAG.
    + zbr Rfd false.                  (* [comment removed for export] *)
      fin_tail K true EM HAG.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ainv_recx : forall w a b c r st lf cf r' W',
  ainv (cxc w a b c r) st lf cf -> b <= t_cout st \/ True ->
  ainv (cxc w (t_cin st) (t_cout st) W' r') st lf cf.
Proof.
  intros w a b c r st lf cf r' W' (R & Wn & Mo) _. destruct st.
  unfold ainv, RNG, WIN, MODE, tables_live, ctable_live, cxc in *. icx_cbn.
  split; [| split; [exact Wn | exact Mo]]. destr_conj R. split_conj; try assumption; lia_std.
Qed.

Ltac lia_std ::= lia_std_stock.
Lemma M2v_nonneg : forall w a b c r st lf cf, ainv (cxc w a b c r) st lf cf -> 0 <= M2v st.
Proof.
  intros w a b c r st lf cf (R & _ & _). destruct st. unfold RNG, cxc, M2v, Wv in *. icx_cbn. destr_conj R. lia_std.
Qed.
Ltac lia_std ::= lia_std_fast.

(* [comment removed for export] *)
Lemma fp_call_u2 : forall w cin cout W0 ra M0 M,
  mpostL R_segs M0 M (fp_call (cxc w cin cout W0 ra)) ->
  mpostL R_segs M0 M [(u + -1024, 1024); (u, 112); (p, STATE_SIZE); (BUF, 262144); (w, if w =? 0 then 0 else WIN_SIZE)].
Proof.
  intros w cin cout W0 ra M0 M H. unfold fp_call, fp_loop, cxc, wsz in H. icx_cbn. cbv [FRA ZS_OFF ZS_SIZE] in H. cbn [app] in H.
  replace (u - 1024) with (u + -1024) in H by lia. exact H.
Qed.

Lemma fp_u2_ok : forall w, wok w -> ranges_ok (fp_u2 w).
Proof.
  intros w (W1 & W2 & _). pose proof two64_eq as TW64. unfold fp_u2. cbv [STATE_SIZE WIN_SIZE FRA BUF] in *.
  cbn [ranges_ok]. destruct (Z.eqb_spec w 0); lia_std.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Handlers.
Variable B : Z.
Hypothesis IH : PCALL B.

Lemma u2_krl : forall (site : bool) cin cout W0 Mc,
  0 <= cin <= n -> 0 <= cout <= 262144 ->
  M2e (cxc wph cin cout W0 (ra_site site)) <= B ->
  framed (fun X => mpostL R_segs Mza X (fp_u2 wph)) Mc ->
  KRL (cxc wph cin cout W0 (ra_site site)) fin MD T Mc.
Proof.
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#'nvp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p'4g02kFS10g000]S11Q!s%$g002`S12g01E7S13g01MgS14g00DoS15f3O2S16Q14f3p,1nO2O2Q13Q!s9&g00EMS17g00<nS18Q!s%Ug00>8S19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1!sH%@!s/%!s3%AO1S1B!s2%CO1S1D!to%4g0:biS1Eg0:]mS1Fp,3wphf5f!u'$:dUS1Gf6O1O5O1p,1BO2g04dlS1HQ12g00YWS1Ig00QfS1Jp,3Mzaf0g0:fFS1K!ss%O1O4i201XpB0120S1L!vK%Mg0000S1NQ11O1Q12!w,%4=S1O!w;%pB1000!s2/g058=Q!tu+=f<f;Q1Gf>O1O5f3f5O3g0:h8S1P!sL,>f=f<Q1Gf?!sL&2f1O4g007<S1Q!tD$3>9S1Rf5Q17!waV!s%|C!x2,!x:,S!s1,TO1S1U!sK5!s$SS1VO2Q1!v\$1TJS1Wg0:iWS1X!vd,@f?f>Q1GfAO1O5S1Yf5O2Q1EQ1YO1O2!wr'4g0:kBS1ZQ!sH%g02M]S1[!sM&g0:l_S1\!s~,Af@f?Q1GfBO1O5p,3finf6!z@$8O6g00l7S1]!sV,BfAf@Q1GfC!x<$9O2Q1IQ1Jf@f:g00[9!sQ,CfBfAQ1GfD!{#%O4p,4Hwphg0:W<!z\'f6Q!yD/EfDfCQ1GfF!t-$:f9f8!yD$\iS1^g00^MS1_g00_oS1`g019k!sc,FfEfDQ1GfG!vC%af;f:f9O4S1bO1Q1_Q!sY$;IS1cQ1af;O2O1!s:%>FS1dQ!sX,O1O2O2g013bS1eQ1Jg015DS1fp,2fx!s6$0@;S1gQ1ag02:iS1h!sV$8LS1if>g02XgS1jg001[S1kg002;Q11O2O1S1lO2f=p,2MDO6p,1TO3f0Q1bQ1c!uC,GfFfEQ1GfH!v$$<O2Q1d!sE,HfGfFQ1GfI!sE$!}B$O4g01C<g01CWS1mg01A[S1n!}V$1S1oQ13Q!}%&1ERS1pf>O1g00<PS1qQ19O1O3Q13g00DUS1r!sR%Q1nf?O1g01G4O3!s:3HdO3O2!s|+JSS1sf?O1!{5$!zV,!s^-!tA$1L!sr$3Q14!~S$:O1S1tg01NCS1uf?O1!#7g%4Q!s5%Q17g00=SS1vQ1v!sW&wO1S1xO1S1y!sU'g01OeS1z!sZ%!s=+!t3$vQ1?O1S1{!tP$QGS1|!t8%S1}!sM'|!t;&!~_$v!s%-;O1S1~!vg$20!}p&2S21!t--9!s~$RhS22!s~&2!uZ'!s8%!s~4!#9E$24O1S25!sy'6!vG$!s|%5f0O2S27Q1Wf0Q1zf@!zW%S28Q14f@g01Tf!wA%VSf1O3!t3%24!~s,i211jpB112!s`$!s$,!wb<XF!wb&!v4$!uY%!u@%26!tg'!w#$g00:US29!vU'!un'!w<&1Q!tt&f1!te&5O1S2:!th,21i!th$2g01Z:f?f=!tq:g01[`!tp&!tr$]F!{q,JfIfHQ1GfK!~U$2;!so$3!uV<^l!z:'g01`^S2<!u4%:O2S2=!x?4b@S2>!x?'?!x<$>!x<+AO1S2@!voBcc!t?%2?Q1W!sd/BO1S2AO2S2B!se>eS!se&=!sk'3Q2BQ1Wg01gFS2C!u5%A!xGDhi!tV,!si&Q!sd&!#<hS!z|,DO1S2EO1S2FO!#;+<!th0r!th3jZO!t|4lKO3O2Q2B!s\%!y01O2f0O3Q1oQ1^!#8#$!#42&3`4S2GfB!|r'8!tw+HO1S2IO2f@!|6%!s\,Q!sW+9!|G$,1u!sI:!st&2!z,'!sL9:O2p,2gp!sE92H!sE$t!sE:1wO2Q29p,1u!w]1!uC$!u<%JO1S2K!v{'S2LO2S2M!t=:J!sv:8Q!sn%NO1S2OO1S2PO1S2QO1S2RO2S2S!to:xO2!#6O&!s%s!#5]%!s$XS2T!ux:N!#B>%!sC8K!sC>18Q2IO1S2U!wy$s!sM;v!sM&V!sM%6!t9:F!sE%7!sl=!|V$W!sM%8!zB=vQ!},%XO1S2Y!sU%9!s|=!sM$ZO2p,3s10!sN%!sz48!#9,$1S2[!sP&!{E$!}-3!s$3Q1eQ1JQ!#AP+Q1gQ2;!|9/ifBQ1lO2S2\fA!#A,0<g02H9S2]g02HUS2^!td,CQ!}c$AO3Q2]Q!s@/E!yC$!}a-!sG3G!}_1PO1!sJ5I!}]/!sC3K!}[/!sC3M!}Y&M!sA5O!||&S!sA5Q!|F%2T!sA5S!z`,!sA3U!z^,!sA3WQ!zT-!sC3YQ!zJ-!sC3[!zH/!sC3]Q!z>-!sC3_Q!z+-!sC3aQ!yz/!s>,bQ!yh/g0:nG!#=P%kfjfiQ1GflO1fhfbfWO8!#Jn%hfbg02WgS2_Q1kQ11Q11O2S2`g02XGS2a!s9%!#5/'qQ1@O1S2bO2S2cQ17!s6&dO4S2eQ2_Q2`Q!s\'!#5b02[O1S2fO1S2gO1S2hO4S2i!sY5pg00dWS2jO4!sC2g0:XlS2kQ1DO4S2l!sb43wphQ10!#:?$=\S2m!s:'5O2S2nQ15g02RPS2on010!s#$20000O4Q1jQ2`O1S2pO3O3O3S2q!s,%rO4g067NS2sQ!#UU'ifcQ!#UR+Q2rfef!tF%69=f0!sB-O2S2tg06:dS2uQ2r!sA-f1g0567S2vg04cIS2wQ2cQ2d!uN2Q!w/&!#9H-0!#76-xO4S2y!s\4S!s\$;O1S2zO4S2{!sH4MQ!s@%|!wL6!#;[518Q2g!#8[2}!wm,!wW?Q!wD$Q2@!w?1S2~O4Q!w:+30!s,%1O3S32O3S3!#B$$w!ya$2hQ!s;%4!s;+pQ2}!s;&5!s;%Q!y6$!s:&6!sO'!tW$2~!s=&7Q2^O2S38O2S39O2S3:O2g04boS3;!#Ep%2cQ2cO2!s1$9!w^%O2S3<!s4'xO2S3=O2O2S3>Q1r!s]'S!s]+!sR&SQ2zO2S3?!#7m$!sO+M!sO3M!sO&@!sO0!u[%!sP/!um&O2S3A!sz2k!sz3!|:$2S3B!sz2!v-%!s|1!vB&O2S3CO2!v/%RS3D!#9{-1Q1jg02YGS3EO1g001;S3FQ!s3%2^9S3GQ11f1O2S3Hg02_5S3IQ11!sE$bAS3Jg02`7S3K!s;'`bS3Lg02aAS3MQ3Mg02aaS3Ng02cIS3OQ!sQ&Q3LQ!sG$Q!sB%mS3P!}#$2gGS3Q!s1%dXS3R!tt$!xD$Sg02ebS3T!z?$bO!xk$Ug02e;S3VQ3UO4g02fES3WO7Q!t:9Q!t5$Q!t0$Q3UQ!ss&dO2O3Q3V!s?4x!t4%XO4Q3WO7O7g02iX!t$,NO2S3Yg02j:f0f2g02jlS3ZQ10g02kfS3[O2S3\Q1Q!s9%lFf0f2O2Q3[O3dg02m!wM%5f1O3O4S3]i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!#Rd-29f0!vC$S3^Q3^!{a+3^!ud$!s1'!{^$_O!#K,$126f0p,1uO1i277__arith!t6$7O3Q1rQ3>Q!#5,'31O3O2eQ33eQ2vQ34Q3:Q!}#-!so$!tE&!~O&O2S3`Q!|v'a!|v/!sT,3`Q!|l5!sE1!|b5!sF1!|W4!sE1!|M7!sH1!|@$Q!|;5!|%$Q!|1&Q3HQ!{u&Q3J!z+9!zC@U!z0$S!yr&!zpHS!zW'h!zp+!zZ,Q3YQ3]!yO%!yC%!y:%!y233^f0!w`'f0!sr$Q!xs7!xh0a!#7^-!xi'4!xi%5Q39g04b8S3b!xn/p!vp&A!xb+c!xb2!sH-!xb$S3d!xe2!sH-!xe$S3e!xh3!sI-!xh$S3f!xk2!sH-!xk:!sH-!xk/S3gO2S3!zx$iO2Q3bQ3dQ3i!s/$eQ3hQ3;Q3fQ3g!y7wS!y70S3j!y:Q}!#4k$k!sl$k!y=Sf0f0O2S3l!y?,}O2S3mQ3m!yB2p!yB,!s$%!yH$c!#=k-!yH'5!yH%6Q38Q!yC-Q2k!wG&B!yB+n!yB/!sG0!yA&o!yA/!sG0!y@&p!y@0!sH0!y?&q!y?/!sG0!y>$S3r!yA2!sJ0!y@,S3sO2S3tO2S3uO2S3v!yC&oQ3v!s/$pQ3u!s/$qQ3t!yL$rQ3s!yLZ!xwQ!#>s$wO3S3x!xz$x!xzQ!xq-!sq%yQ3y!xq/Q2k!xp3!xr&n!#CJ,!xq'6!xq%7Q2^!xq/!#Gn%!v{%C!xt+z!#380!sJ1!xw&{!#3:0!sJ1!xz&|!#3<1!sK1!x}&}!#3>0!sJ1!y$&~!#3C3!sM1!y'$S40!y-%41O2S4!s8$3O2S44!y-&{Q44!s/$|Q43!s/$}Q4!sA%~Q41Q3;Q!si$!wI$!y:4g02][S45!xU$GQ11f2O2f1g02^WS46!y-$O4!y]m!#Bd$!#Uu&S47O3S48Q3VQ48!ybJi284__x2!s4$8!uM'!ys/f!t%$9Q49!yr,!s+$8f0Q2~!w-'!y~3!z$&z!#J80!z''7eQ2]O4!s$'!t@$3g06<US4:!#LP&iQ30O3S4;Q32O2O2eQ!sB,eQ4;O3!s?$!s=%r!s@'!#Nb'!#NI'|Q!#Pu$O3S4<!sV,!#PM-ef0O5i292Hx!v$$9i2:1!s1%:O9Q1HQ1LfcO2Q1O!#x2/nfmflQ1GfoO1O5f0fbfaO4!#V-%1RfeQ!#{W'Q1WQ!#{M-pfofnQ1GfqO1O5S4=f2O2Q1EQ4=O!#{M-Q1ZQ!sC'[!sC&Q!#{>-qfpfoQ1Gfr!#{>,3fefdfhO!#oL'5g03c7S4>f4O!#t@+!s5%!$,>$!sP+Q1s!sK0!s5%Q1D!s8'fq!sI45g05>US4?!t,1!s5$Q17Q2OO1S4@!sW1@6S4A!sW-WQ!s5%g02LFS4B!#R}&!#ik$4C!sv&O2!t/2g02LcS4DQ2z!uH&!sI,g02M@S4EQ1D!u'+S4Fg00MAS4G!t}1G!u_2Q4E!s;'4FO2!ul1!u>%qQ1TO1S4Hg06LjS4I!sH'WQ!s2%!u;$!sI$J!td+!#mK'p!sH%5!#mI+!s8&!#zb&!t:05g06c6S4K!t2-!s2$!y|$!sQ1Q2!xX+W!s2&!tX$UO1S4L!sT5C!sT-!s2$Q!sL7<!sL-<!sL:g06TMS4M!ts-M!sQ=UlS4N!sQ-N!tJ;1u!sL,!s2%!sL8|!sL-|!u><2!u>-2!sr<z!sr-z!sL3!u6&WKS4Of!y\0!s5$!#Zy,v!s/,2!$021S4P!s^$g02I1S4Qp-0g06QOS4R!sk%3Q27Q14f0Q4P!#:`$SQ2^Q2^i2;1on0112:00031012;0!#v&%!sn'RnS4T!u-%!s\&!sW:!uC'NKS4U!uC0!s=$OmS4V!s=-!tf+Wf0!u^&2QO1S4WO!#}i$4X!se+fhf1!vc&!s1%!#x+%!#56$!#{y$!sx2!u`'Y!sk,g!sk,!s1$!wO&!sk/O!s$b!$,i/sfrfqQ1GftO1O5f5fgffO4Q1mQ1nf6O1O1!#mB7!sf+uftfsQ1GfvO1O5Q!#mW/mQ1lO2fl!#mT/i2<6Hreach!uD$<i2=5MODE_!s5$=i2>4RNG!s4%>i2?2EM!s2$?i2@4HWle!s4$@i2A3PRG!s3$Ai2B2AI!s2$Bfb!#=r&!s%@4QQ4Q!sJ@!#;C+p+01\p+01[p+01ZQ1Gp+01]O1O5g02JfS4Z!$45$!$5U$!$7^$!$1T$!$4{$f7!$6]%3f2f1f0O!sg$Pp+01O!#<3,p+01S!#<6;p+01^!tG$!t^$!tT&_!#<B$[Q4Z!$2}$!tVKOGS4\O!#<v$[O!#<v3[Q!sD%[!sD&!#<w-!tF$!t],!tX&`!#='+Q4ZfI!t]O!v/%Sp+0!u|%V!#=e,Q4>Q4Z!$+_$!sxKOGS4]O1S4^!#4[+^!#>;4Q!sK%_!sK,_!#;Z,!u]$Q!sD-15Q4?!sZ&`!sZ,`Q!#>,/Q4A!sJ&a!s<&WQ4aQ4BQ4CQ4`O2!s`0!#=a$^!s</EQ1D!tE$S4bQ4G!ss&c!sG,c!#=O2cQ4bO2!ty,!s?%HQ4I!sc&dO!#9j$dQ!#=27!sL&e!#=6-4e!#=2:Q4K!sW&f!s}&f!#=,8!sL&g!sL&g!#:?7C!sL&h!sL&h!#<}8!sL&i!sL&i!sL74M!sL&j!sL&j!sL8N!sL&k!sL&k!#<s8!sL&l!sL&l!#<s8!sL&m!sL&m!#<s8!sL&n!sL&n!#<s8!sL&o!sL&o!#<s2Q4O!sI&p!s<+4pQ!#<H%!#;S$Q4R!sJ$!#;OB!sS&T!sSH!tL&U!sS$!t_0V!s9/1Q!#;U,!}}$!#:k'!s4+!#;[9!#;I,p+01U!s_0U!#;O~!#;O%p+01ap+01`!~U%!#5&$bO1O5Q4ZfK!#4-N!#4|$Up+01T!#<:&Q4ZfL!smOOG!#<k$!$5@'4Q15fJ!$F<$!s8&fJ!$RW%1!sK0I!sK1IQ1D!s80!uP$!sL2Q15fG!s^1GQ4@!sJ4H!s8/WfH!#5-$!sa$!sc3DQ2z!u#$!sj04EQ1DfIO2S4qfF!s[1F!tx3Q4EfFQ4qO2!t}-!sB+HfL!$IC%Q1WfL!#52$!yM$!sI%!#57%fK!#5-,fK!#5,-!sx215fE!sx-E!#5,$!sx'!sL-D!sL-D!zX%!sL6C!sL-C!sL<B!sL-B!sL<?!sL-?!sL<>!sL->!sL<=!sL-=!sL<<!sL-<!sL<;!sL-;!sL<:!sL-:!sL1!sI'9O!xy09!#GC$!s8'4Qp-0fA!#4W>!sR2@!sRH!tJ%8!tJ0Q15f7!s8/!#5-3Y!#4M/Y!#5-9!uh&!#533X!sd0X!#53:!$7'C!s$C!#I/?p+01c!~g$p+01a!#5F%d!#I;3p+01[Q1lO2p+01Z!#IA/S4rf2!$2o&!vU$KO!s6,fM!#BO%!sG/N!sG/P!#@V$!s6'p+01kfR!sX2!s6/fT!#BI$!sF/W!s6,WfY!#4=%X!uv$!s]+Z!#4;%]!s=0!#49%^O2f[!sT/]!te1Q4Ef_!sR&bO2O2fb!sD+!sJ,Hf!#@O$fiQ4J!sd,!#41&j!#41-j!#B8/!sp215f!#Ag$fh!#J%$!sF5!#@m$f!#@F$!sF6!#?s$fn!sF;p!sF%q!sF;q!sF%r!sF;t!sF%u!sF;w!sF%x!sF;z!sF%{!sF;}!sF%~!sF:p+01A!|N+B!sL/!sF+C!s9-p+01E!#A\$!s9%4Qp-0p+01O!#A/?!sS2P!sSF!tN+J!ta5!|&-!#3W22n!~q%S4s!uL%!s7%!#Ab?!sQ2!#3G4g02Pm!#IY&V!#KF%17Q1>O1S4tO2O3g0:5T!#Q/$3!#_A$S4uQ15O2g0:64S4v!#J'&!s<$3S4wg02T3S4xQ4wO1O2Q!sI+!sl%2!#Qu+S4yQ4xQ4yO1!#48B3=p+03<p+03;!#48$3>!#48635!#48&34!$_03!tT-3!tT/zp+01Qf0O1Q1WQ29!~j$9!s/'zQ4Ep,1np+01fO2S4{!#5@$cO2!~R%p+01e!#6M$7Q1SO1S4|O2Q4{O2!sj%!u1$Q!s;%!sq'3>!#7%$g0;0>p+037p+036Q4Zp+01jp+0!#6X$hp+01g!tJ$!t6$p+01dp!#7A0p!#Ek'p!#UX0p!#W8'p+01Yp+01Xp+0!#H;%p!#EY+GS4}!v5$!wh&!w#$@O1g0;24S4~!wN,?!u2$!wX$!sM,Q!sd<3jS50Q4}O1p+01SQ3b!|}%3>Q1s!s>$O2!}s%O3O<Q2!yB'2!sj$7!$IH313!sG3!$HB&S51!sD5!$HE'S52!sb6!$HH&S5!t$6!$HK'S54!sD6!$HN&S55!sD6!$HQ+S56!tH6!$K&+S57!sf6!$K,+S58!sF6!$I<+S59!sF6!$I?+S5:!sF6!$IB+S5;!sF6!$IE+S5<!sF6!$IH,S5=!sD3!$IN,S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5J!|y$2aQ2vQ51Q5Jp+02Y!s4$2Q5Ip+02W!s4$3Q5Hp+02U!s4$4Q5Gp+02S!s4$5Q5Fp+02Q!s4$6Q5Ep+02O!s4$7Q5Dp+02]!s4$8Q5Cp+02[!s4$9Q5Bp+02M!s4$:Q5Ap+02K!s4$;Q5@p+02I!s4$<Q5?p+02G!s4$=Q5>p+02!t5$D!#x$+!s$5!vw4g0097S5K!{V<g00GIS5L!{[&!sF62<GS5M!{]&!sf7EkS5N!{_&!sf7=eS5O!{C&!sF7?CS5P!sF>@aS5Q!{e+!tP7>]S5R!{g+!sH7AYS5S!{i+!sH7JES5T!{k+!sH7KcS5U!{m+!tx7B?S5V!{o+!sH7C]S5W!{q+!sH7E;S5XO!$R=4!sF'FZS5Y!{u,O!#H\=eg0;5YS5Z!sb$O!#8:$PQ10Q!$|},5Z!$jU$!#eB+!#d+$p+0!#:A$mp+01lp+01kp!#9@~1XOGS5[O1Q1sQ!s-$50!s-%!#8N$D!#fk,5[!uI$p+036f1O6!$T{$p+03;f2!$OL3!$B&%zO2S5\Q1t!$S^3!$c=-=O1S5]O2S5^!sQ&pO3S5_O3S5`O4Q!$Rc,p+03<f3!$Rf-5`p+02Hf!$OX$tQ2uQ5`!$RP/Q2vQ2wQ!tW$!$NL$5aQ!$Nw$!t@$!s:&bQ2^O2!$DK-Q5\O2!s1$9!sd%O2S5c!$2S&5!$>C-S!sR+5c!$DH5!sD0!$N'5!sE/!$Mw4!sD/!$Ml7!sG/!$DD~!$DD2!|7$!$=a+!x]$eO3S5f!$D]M5f!$8P&!v~$g!$D`]!$>@%!tV$h!x%,h!t%$!$DlC5d!y=-!$1Q%5aeQ2vQ!y3$!y11!$Kt+!zu%2S5i!y1+j!y11!sR&5i!y18!sD-!y17!sE-!y16!sD-!y19!sG-!y1~!y1B5]O!|r$k!y-OkQ!x{f!#3_$l!ws,l!x{Jj!~~-!x{'b!$7N&Q13Q5aQ4:Q5_!$75-5`!$7&+5`Q!$6^'!#4@/!$6^%!$6X$!$6S+Mp,2IH!#u1$!#8\$21p+020p+01op!#8k~!#8k%OGS5mp+03:p+039Q!#JS-Fp+03Ep+03D!#8l%GO1Q!sU0!%:0$Q50Q5m!#JK$Z!#JK+EQ1s!s>$S5n!#JN/1!#}-62_Q3Eg02Z3S5og02Z_S5p!$Yf$[HS5q!s1%\1S5rQ5rg02\PS5sO!#_Y$!sP$Q!sK$Q5rQ!s>$2S5t!s9'sO2S5uO3O3g02\oS5vO2!{l'O3!{n+!$@G$!$@M-4O2f2Q!$@H'f!sJ1!s>&f5!sZ07O2f7!sZ,O4f3!t$66!sL1!sX1!$AZ+g02_SS5w!}LVQ!$hp$S@S5x!s7+!|x'!s8$5eg02hQS5y!s@$SQ47O3S5zO3!$B9&!#O/&O3Q!sK&w!sA':O2O3O3!~M&4|O2S5{O3Q5zO3S5|g02gjS5}!t?0!sa%2KO2Q!sR%!tG'!sz&x!sz%S5~!~\&g02feS60Q3MO1Q!u}W5~Q3V!tG'HO2S61!#4@&!s}'!sfA|Q5}Q!s[+O8O8!#4?@!$Dw$i2C4__x3!s4$Ci2D4__x4!s4$Di2E4__x!sV%Ei2F4__x!s^%Fi2G4__x7!s4$GQ!|98!#X=9!$F$%62O2f2!#X5&f3O!s2$|O2Q62!#X&&f6!#X#&f0f5!#8g&4!sC&7!sC+!ze$O2!%?F$!tD:2f3O2S63O2f4!tD+5!tD-3O2f6!#]Z,!#]`&!$Gk%!s+$C!s+$D!s+$E!s+$F!s+$Gf0!#44'Gp,1Bp!#5k&lp+01op,1nf8p+03AO9!#7s$!#[T>Q4>Q5m!~{$6!t{$?!s5&!$&|%5n!u--4O2!%H6$eQ1Wg0;7L!#5<$!s:%f3f2f0O;i2H4HAG'!tK$Hi2I3HP'!x+$Ii2J3EM!s3%Ji2K3RE!s3%Ki2L2!s?&Li2M2R!s2%Mi2N5site!s5%NO:!#_H3g0;9<!#^t%7!$|w$65p+036!#l1066eQ66Q10!$4_13Ap+03@p+03?Q1Gf0!#{P%p!#KF~!#KF-p!#]`'OGS67p+03!u6$4O4Q14Q1Z!t|0B!u%,Q1Gf1O1O5S68!u#&!#ML~!#ML0p+01WOGS69O2Q1[Q68!#cD$!$5S/3C!u%,Q1Gf2!#Mc9p+03:O6Q!%Gr,p+03D!si,Q1Gf3!sd$+03;O!$$`2!#=+%!sV$Q1!$I9$!x3&!#>z~!#>z1p+01ZOGp+039p+038!$:Q'!#SO$>!#fe-Gf5!%E$$!#gXA!s`$!#?`$!#?D%!#gU5?!#gU'>!$?&1O2F1pB112O!s+$=i2P3FR!$>h$P!s+$?!s+$@!s+$!wq'!|01!|'%!u8&GQ3[!z3%:!z3&!|/~!|/2p+01UOGS6;p+034p+033!|48!~21!u$+<Q67!zm&<!zm7!|k1!s]+=!zq&6!xD$!zl$!zF$9!zq5!{W1!sh+>p!{H$!zu4!{H1!sU&!vu&!zq~!zq2p+01YOGS6!xR$8p+037!zy2=!$\C,6!v;,3g0349S6A!z|%3[!{#$!%$P1v!$La2!%:k%N!$La'6B!$Ln,6!%VX'S6!v>$>Q!us$3!%Oz$p,1Tg035^S6Eg036AS6F!#Y6$6G!%<f,!tO5!$N81!s82{!tP,!s$?S6HQ2]g036_S6IQ6GQ6HO2dO3S6Jg037BS6KQ6EQ6F!%?r$6LQ17!%?0$6MQ2]Q6IQ6LQ6M!s[&N!sS$LQ15!sC,15!sC&O!sp'XO1S6P!vw1w!ta,Q!sb'PQ6Q!sb&Rg0;:lS6Sg0;<ZS6Tg0;>HS6Up,2Hhg03=>S6VQ11p+03!#KH$QQ10Q2mQ1Rf0!#s^%RQ15!$@A%S6WQ3[O3i2Q1zpB012QQ!sg$!sI$!se,f0!%1m$6X!sU$!sP&3\!#t`%<!#v|$6Yf8O6!#5n'2IO2S6Zp+02jO6f6OD!#5n5!%1_$:`iS6[!uy$9O!$cr-6\Q6D!%-t%!sG/!#q1-!sE6!#o%&!sA5!#n|'!s\6!#qe$!sZ6!#q`$!sX6!#q[$!sX6!#qV$!s?6K!s?;!#qL&!sA6!#p_&!sA6!#pZ&!sA6!#pU&!sA6!#pP&!sA6!#pK'!sB6!#pI'Q15!%3A0!s4Z1!s4f1!slh001S6]!s73^!#<x%>!#EY%_!#4`+!#<{&e!{::!y=0hO2S6`!{08!#p^&!s@6R!{'<!#n>'!sA6L!{':!#q-%!s?6N!{':!#px%!s?6P!s?;Q!{'<!#ow'!sA6U!{'<!#oi'!sA6W!{'<!#o[+!sB6Y!{'s!{Ug!{'na!s73bQ!zvIg0;@6S6c!ze$!vL%O2S6d!seJQ1gg0:aHS6ep,1u!%+K%qp,1n!$yy$!#_Y8!t>$O1S6fp,2zcO<!tJ,!tGM!#B]/!t+0D!#G~/!swe!#CV+!s|BpB012O!s+$=!s+$P!s+$?!s+$@!s+$B!#Ha@g03dWS6g!#EC$hQ!#GFR!s`'i!#GF+i!#GFE!s]'j!#GF[!sh'kp!#GFG!sU%Q!#E~76!ta,3Q!#Eg&6g!#Eg0v!#D>0vQ!#EP$S6l!#Cm2mp!#EP7Q6EQ!#E>G!s8'2OO1!s$=S6n!#CB&GQ6n!#CB%og0;AfS6pQ6NQ!#D4%!#D+$<O1S6q!#Cu,q!sY&rg0;BXS6sg0;DFS6tg0;F4S6up,2HhQ!#Cp5g0;GbS6vQ6WO1S6wQ6g!#C4'!#C^46vQ6XO1!sK/3Z!s?$gO2Q!#CT%!#CGFQ6\Q6mQ!#</4xQ!#;zP`!sm$!#4q3y!smK6cQ6m!#4l-z!~RN!#4gTmO1S6{!#4gwm!#4gt!|w&!#4gei2R1bn0112R01!#:]$p+01Tp!$i8&Qp+02mp+01Op+02`O6i2S4TAILpB212S!s+$Ai2T3Erc!sz$Tf0O1Q4xQ4z!#pq$O!#4V2!$=/$p!{V%Gp+03?!#\h,!#Se$!$?=~!$?=0p+01S!#[]$2p+03!}?$5O6!$]I'g00aQS6|p+03!$sP%!s=&c7S6}!$,:%6Q29g00;2S6~!ud0!$?r7O5S70O!%MU$!#PG0!#RQ'x!#4:171O4!$Tz'!tE,g00HgS72Q70O1S73Q2j!sN;f<S74!sN$g00g[S75!s3$!sU;i;S76!sU'jYS77!sU2g00m_S78Q1JQ70!v=%3!sC-o>S79!s@+2!s@-U3S7:!un$9O1!tA,10fS7;!tA&12DS7<!s3$!y0%O6!sh-PGS7=!tG%!$C^%6!tg0SRS7>!sF;Q7:Q4C!x#-Q73Q2LO2g00VTS7!wy$3!t>%!sS$1t!sS21!%Ze4vQ!%o;+!wy'@!sy$X5S7Ap+032O6O!$X]9!~a6!#;]1!#;W$!#;P27BQ!#jn6f0Q!zo+!xD,7Q29Q!z]2!#@90p+03AO1O5!zZ'71O4!sg,8Q72!#@8=p+03B!sd'j!s_/9Q74!#@:=p+03C!{|%CO1Q75Q7CO!tH0:Q76!#@9=p!$7r&S7DO1Q77Q7D!sg$!z\%!#@C<p+03EO!#i0'3Q79!sT0!#i00p+03F!sT'<O2Q!{+4=Q7;!#7a=p!$#|$O5S7EO1Q7<Q7E!{F,Q!{9%!se/!#h-0p+03HO!#j[+2!$&a~!$&a4!#5|$>O4Q!|j%!tw/H!t|,!tw&I!tw-3!t|~!t|6!tw%?O4!~H0@!}s$!{#1I!u2,!u,&J!{#'LO2Q!~i%=O6!~d0A!so6J!st,!so&K!so&7@O2Q!~_%=!#9M/2o7S7F!sz&B!$>n,2fO1S7GO2S7Hp,1pO4S7I!#4k+!sY8PO1S7JO2S7KQ15!#5B-!sU+!#AG%u!#6#-32<S7L!sw1pQ6qO2S7M!t#$HO1S7N!sw8!sU'!ty%O!tF2!s|4!#5$+~!#4n%2S7PQ2:!s\@6QO2S7QQ77!#C^61!&+&4!#Jd-!s2-2W!#690!#6G2R!#DO/K!xB,Q6c!x@&LO1O1!#DS%!#;~/!v15!tf+!%8O'2S7!%MN&4!#9O%!v@>!u2/!#Kp$Z!u,62S7T!#4/&!&=N&!#9L@7B!#^H%C!#tB'B!#90/S7Uf6Q7I!uJ,CQ!yi&!s9,D!ya,!u<,EQ7MQ7N!sN/FQ!y+&!sL,GQ!xa&!s9,HQ!xM<!w\2Qp+03Pp+03O!w\,R!w\2!tM,IQ!w9,!t=,JQ!vS/Q13!sW,K!#;g5Tp+03S!t7$!t?&U!~7%S7VQ4tO2g05iCS7W!tH/!so$7V!z{$g05jlS7XO4!wU>M!wU+L!#=_0>!s{,M!tl6V!t_$!tv$!tl&W!#3}%4tO2Q!td1N!sg6W!sl,!sg&X!sg&6QO2Q!u,%3!v\,O!#5R5X!so,!sj&Y!#;&$YO!$GZ$!$~w$p+02Cp+02Bp+02Ap+02@p+02?p+02>p+02=p+02<p+02;p+02:p+029p+028p+027p+026p+025p+024p!#9ODOGS7ZO1O4g05XOS7[!w;$YQ7Z!uB$!wY@Q!wY+P!wY1@!v+,Q!v+6!t%$Y!v6$!v+&[!#9I&!v%0!$Yp$p!v3~!v30OG!|'%[!#=P2[!u',!t~&\!#=P,Fp!ty~!ty5!#=P$RO4!%+`1!}}&2S7\!#6t'14!%v`,oO2S7]!~e%2S7^!sL,QQ11Q1R!sO&6qO!$dA%7_!#7,$13g05_jS7!%&I+!sR&!sM%!%p-$4!%xr'jO2!t\'Q14Q7]p,1p!#6p%1!|:$!so$!s^+!sG$!tD$!sj&q!$yG$!sk'!s_>!%cl,!sT2!sQ4g04]G!sS$g01o\!sU1!s-%S7b!s1'!{]>T!{]+S!#8g1cp!#7f$\Q7^Q7_Q7bg0;H@!si$!{U&lp!~h$!#_v&!#7v+!#4^'Q15!$s3%K!ws$p,2gpp,2tpp,2s5p,2s6p,2s7p,2s8p,2s9!#lp$!#lZ$p,2H!so$Bp!#Hg&:p!#bM&4p!#Ts&0p!#S{&!zL$np+02lp+02jp+02hp+02fp+02ep,3Hu0p,5Hzimg!s4$1p,3Hp0!s+$1f3f2p+01nfOfNfDf9f8fCfBf5f=!$^/-7a!$&n'f2g06nR!#6:$3S7d!s@,3g05n!wO$e!yJ$!$_o+f4g00C7!zY+f!s@,5Q5L!#s`$O3S7g!s?,6Q5KO!&@l+q!#b^$7!|3$iO3S7j!sR,7!#t3+O3S7k!s@,8!#t2+O3S7l!s@,9!#rd+O3S7m!s@,:!#rc+O3S7n!s@,;!#rb+O3S7o!s@,<!#ra+O3S7p!s@,=!#r`+O3S7q!s@,>!#r_,O3S7r!sA,?!#r^,O3S7s!#;+$f?!v-/;O1O2g0700O4S7t!sI&@Q!#G|+u!s:&A!s]'!#;;'S7v!sB&B!#A6&S7w!$aJ+lfC!$a#27iQ6q!$a>+!%bm-pO3O3S7xO3S7yO4S7zp,4HZE2fEfD!%MCGC!$a[2mfD!$a[-7yp+039!$a[-7y!$a[6!tt$!$aG$7{Q!&1T%SQ2z!s:&|!s:'M!s:,}!&1Q$7~!$at17i!#5,&!us&2S80!$[i&81!$[i/!sR'80!$[i6!sD/!$[i5!sE/!$[i4!sD/!$[i7!sG/!$[i~!$[i@7hO2O3S82!$[iM82!sc&6q!&#P_!$[q$!~{$83!w{+83!#;V$!$[qB81!yP-!$[q%7{eQ2vQ7|Q7~!%y90S!#:R%?!xx+4!xx0!sG/!%s@$85!x{0!sG/!&6v6!sE-!&6j5!sD-!&6_8!sG-!x{3S86!{I%85Q86!y/w!y%12R!y%%7Q3VQ87!y/O7Q5eO3S88!sa$8!y&T!$go$RO2S89Q89!y&,9!$h,$8:Q8:!y,=!y/&4!#3E,!y/'|!y/%}Q!%yO0Q2M!w?&@!y/+;!y/1!sG-!y/&<!y/1!sG-!%yF$8=!y22!sH-!y26!sD-!y29!sG-!y21S8>O2S8?!%y-$8<Q8?!y>$=Q8>!y>~!y>'L!y>%@!x[$@!y>O@!y>&A!sa$A!y>ZLO2S8BQ8B!y>,B!y>&CQ8C!y>?!y@&;!#9K,!y@'}!%xd+Q13Q7{Q4:Q7x!$h>-7y!$h>+7y!$h>+!#:{/!$h>7S8DOFpB0000!s+~!s+4i2U3Hw0!tT$U!s+$L!s+$M!#D^-4xQ7aO1Q!#DL'7e!uB&3Q7fQ7gQ7jQ7kQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ!#?2&1!#?2M!v9~!v9@V3Hw!&@r$V!v9/Oji2W2_H!s4$Wi2X2W!$$V$Xi2Y2W!&$;$Yi2Z2W!sd%ZO4Q7ceQ7ce!sZ'[5Hmod!s5%[f1f0O2n20!$#f&12!s/&!#Lh=P!#Lh'O!#|80i2\3C80!t%$\i2]3C7!ta%]!t6=i2^3_H!u<%^i2_4Cp!s[&_i2`3_H!s3%`i2a3_H!uL%ai2b3_H!t7%b!uO'c3Cp!s9%ci2d3C88!s3$di2e3C6!$e:$eO4Q7Uei2f6Hcodes!s<$fi2g5Hlen!s5%gi2h4STRM!s4$hi2i3SAT!s3$ii2j3Hin!s3$ji2k2HK!s2$ki2l3CS!sL%li2m2Ww!s2$mi2n3Wo!tt%ni2o2Wp!s2$oi2p4Wstk!s4$pi2q3RO!tA%qO!#3j$J!$9i5:UP!wM&6!wM+5!#Q708EeQ8EQ10!$6,@!$`r%!$5|Q!$_R%8F!$5{'8F!$5{D!$^2/!$5wS!$^2+!$5sC!$^2%!$5r<!$\^I!#t=0!$\^3!$+w6!$\N-!$\G>@!w]3!$%00!$XM'!%A|,!w^+6:Q6;!w=%6:!w='6<!vw'!$de,!uv$!vw%6=p!w+$!vY$6>!$bR/!$X/1!$1J,S8G!$X/+!$9A1!$W8$=!#Wn%<!$8f,JQ6K!$7V&RQ6SQ6TQ!$St%!$6}+;Q!$6P+W!$6K-!#P-$1!#UF$0Q2m!#3>$!sI$Q4x!ty%f2!&zc$S8H!%t2%!s@+1f!&i/%!se'2f1!se&!sQ%S8IQ8H!sF,3f2!sF0g08Rg!tC%f0!#4]/0!#4]&r1y!t|$r!s+$:S8J!u,&8!%yH$r!s+$:S8Kf0Q6Y!$96%2_Q3EQ5o!$z1&tg05f1Q11g05fZ!sh$!%U:%2Q!$z0$Q!$z'9!#Ag,!$uN8g05g;!#B$USg05:M!%0P&5O!#N=&O6S8L!$uk'8L!$u?BS8M!xN'1!$XU$3Q3D!%x}&!wn%!s<1!$r[-S8Nf0!$Xt%=!$Xt$8Of9O!&;N'i2s1H!s3$s!$_|'2IO2S8Pp+02iO6g04ma!$+N7!$_;+!z~;!$@f1!#uw18!s%B4!#v:?!s$,S8!$]C'GQ8!$]C$Q!$^#+KO1S8RQ7J!sK&!s2$!sK$g0;Iog0;K]g0;MK!|f$f6O@!$?O6!$T;'=!$T;$8S!uc,!$>P>bQ!sPKd!sPK!$>jG!$+q-!$LK6!t:M!#6[-!s|0!$LK0!swe!$LK6!s|8!|$$!$LKQ!#8e1!$?s%!#8e8h!#8e+h!#8e'i!#8eAjp!#8e,k!#8e8!#8S$!$Jn1!$iW$!$J;$!|S7oQ!$I'+rQ6sQ6tQ!$HR3!#8S-w!$dS-1!',m'0Q6vf0O1!sD$!s8%f!$HK$S8T!#3W,0f0!#8q$!s[+1!s[&!#8D&UQ8T!sD,2!sD0g0;O9f0O1!#8@8!td$RQ10Q8UpB112Rf0Q2m!#8%$O2Q8JQ8Kf0Q8OQ15Q8MQ!#4o,>Q1VO2f:!#4l+!#4g$!s6&sQ!#4b'!$JJ86x!}BLy!sPLz!}l}{!}lxm!}lu!$IP3!}l\!$IK4Sp!$IF%1P!#p]&1Np+02_O6i2t4EXIT!xm$t!sh$Tf0O1i2u1si2v1ei2w1nn211112u00021112v1112w!s[$u!uaD;p!%<7-!uM$O!${t63!#J^'2!um0S8VeQ8Vei2x4TW6!#=r$x!tED!t@%p+038!tE&;!tE82!tE+1!tE2WeQ!s&-!v;$>i2y3F5!%4e$y!tX$yi2z3F5!%5-$z!s9$zi2{3F5!#?f${!s9${i2|3F5!#O\$|!s9$|i2}3F5!#3m$}!s9$}i2~3F5!#Pq$~!s9$~i303F51pB0130pB2130i313F49!s9$1i323F5!~u$3!}}$!s+&1i333F4!ty$33i343F48!s3$!v`$!s+&3i353F4!ty$35i363F4!uA$36!sF$!s+%5i373F4!ty$37i383F4!uA$38!sF$!s+%7i393F4!ty%9i3:3F4!uA$3:!sF$!s+%9i3;3F3!u4%;i3<3F4!u4%<!sF$!s+%;i3=3F3!u4%=i3>3F3!u4%>!sF$!s+%=i3?3F3!u4%?i3@3F3!u4%@!sF$!s+%?i3A3F3!u4%Ai3B3F3!u4%B!sF$!s+%Ai3C3F3!u4%Ci3D3F3!u4%D!sF$!s+%Ci3E3F3!u#%E!s9$Ei3F3F2!tl%Fi3G3F!#]c$3G!sF$!s+%Fi3H3F2!uG%H!s9$Hi3I3F!%<8$3I!s9$Ii3J3F!#F8$3J!s9$Ji3K3F2!u#%K!s9$Ki3L3F2!uG%L!s9$Li3M3F2!u#%M!s9$Mi3N3F2!uG%N!s9$Ni3O3F2!u4%O!s9$Oi3P3F1!u#%P!s9$Pi3Q3F1!uG%Q!s9$Qi3R3F1!u4%R!s9$Ri3S3F1!u4%S!s9$Si3T3F1!u4%T!s9$TO4Q4r!|K%<p!#4h+>p!#4h2A!s+$Bi3U5wnext!sk$Ui3V5whav!sh$3Vi3W2nx!s2$Wi3X5s!sA+Xi3Y5ndis!s_%Yi3Z4nlen!s4$Zi3[5nc!#\U%3[i3\2db!s2$\i3]2l!s2%]i3^2dc!s2$^i3_2l!s2%_i3`5extra!s5$`i3a6offse!t:%ai3b6length!s6$bi3c3r!sC&ci3d3ou!s3%di3e4bits!s4$ei3f4hold!s4$fi3g5cout'!s5$gi3h4cin!s4%hi3i5flag!s`%ii3j4la!ub&ji3k4!#_&&3k!&HZRi3l6t_modei3m6t_lasti3n7t_!t?$i3o5t_cini3p6t_couti3q6t_holdi3r6t_bitsi3s5t_!sC$t5t_reti3u8t_!v6%i3v8t_!vR%i3w7t_!vm$i3x4t_lci3y4t_dci3z4t_lbi3{4t_dbi3|7t_!x#$i3}6t_nleni3~7t_!xY$i407t_!xs$i414t_nxi427t_!yI$i437t_!yc$n011220101G113l13m13n13o13p13q13r13s13t13u13v13w13x13y13z13{13|13}13~140141142143f^f]f\f[fVfTfSO7i443HA!~I$44i452H!|Z$45i463HB!x4$46i473F1!~%$47!sF$7i483F1!~%$48!s9$8i493F1!~%$49!s9$9i4:3F1!~%$4:!s9$:i4;3F1!~%$4;!s9$;i4<2F!~$$4<!s8$<i4=2F!~#$4=!s8$=i4>2F!}~$4>!s8$>i4?2F!}}$4?!s8$?i4@2F!}|$4@!s8$@i4A2F!u-%A!s8$Ai4B2F!u,%B!s8$Bi4C2F!u+%C!s8$CpB!#@>$212Oi4D2F!t|%D!sD$Di4E1F!s7$E!s7$E!$=+6!'B6%hO2Q!'B#3S8XeQ!s&&!t3$!#3g-W!s+$>O4i4F3AI'!t1$Fi4G2Hw!s2$G!tI$!#=:$!#A~4!#4<%!sJ$6i4H2cf!s2$Hi4I2l!s2%Ii4J2!}:%4Ji4K2!$d8$4Ki4L1M!s1$Li4M1R!s1$Mg0;OZ!uO&!#@6%!}C%Q1Gf8!#bn+!#L#'f4O6ei4N4HAG!vX%Ni4O2H!td%Oi4P5Hc!#3a%4Pi4Q4Hc!#g1$4Qi4R2M!t]%Ri4S2W!sg%Si4T4!sZ+Ti4U3!sY'Ui4V4site!s4$Vo").
Qed.

Lemma u2_krx : forall (site : bool) cin cout W0 Mc,
  framed (fun X => mpostL R_segs Mza X (fp_u2 wph)) Mc ->
  KRX (cxc wph cin cout W0 (ra_site site)) fin MD T Mc.
Proof.
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#%AAp%1p%2p%3p%4p%5p'2g02kFS10g000]S11Q!s%$g002`S12g04dlS13Q12g00YWS14g00QfS15p,3Mzaf0g0:fFS16p,3wphO1O4i201XpB0120S17f0O2g0000S18Q11O1Q12!t3'2T3S19g007<S1:!s9$3>9S1;f1g00EMS1<g00<nS1=Q!s%~!s%~!s%%g00>8S1>O1O1S1?O1S1@O1S1AO1S1BO1S1CO1S1DO1!sH%E!s/%!s3%F!s/'G!s<,!s$wS1H!wp$DoS1IO3O1g058=g0:]mS1J!xM%f9f8f7g0:dUS1Kf:O1O5f2f4O3g00NaS1LQ!sQ+:f9f8Q1Kf;O1O5p,3fin!sP%32<S1MQ15f5g00:US1Ng00HgS1O!se,;f:f9Q1Kf<O1O5O1Q1<Q!vT%PO2f3O4g01CWf4O1Q14Q15f:f7g00[9!si,=f<f;Q1Kf>!si%O4p,4Hwphg0:W<!zo'g00\iS1Qg00^MS1Rg00_oS1SQ!zP'`4S1Tf:g00=SS1UQ1U!xD$!x<&VO1S1WO2f8O3O1Q1RQ!sa'Q1Tf:!sT$>O1O2p,1u!sI:!st&2Q1Kf@O1!sL:?O2p,2gp!sE:V!sE$tp!tU=!z7$XO2Q1Np,1u!vp$!zc+!uK%!uD$YO1S1Z!y-,[O2S1\!s~:Y!sv:=Q!sn%]O1S1^O1S1_O1S1`O1S1aO2S1b!tw=XO1S1cO2!sx$U!s%~!x3'dO1S1eO1!s$[S1f!uD:]O2Q!|]%!sC6Z!sC?=Q1WO1S1g!xF$s5!vM=!sM$h!sM%6!st=!xV+!uk&iO1S1jO1S1k!sb%7!t1=!sM$l!sM%8!t1=UQ!s|%mO1S1n!sU%9!s|=!sM$oO2p,3s10!sN%!u,7d!u#%p!sP&!|/$O2!s$Ag013bS1qQ15g015DS1rp,2fx!s6$0@;S1s!#30+?f>f=!}4'5S1t!}J,g018LS1uf:g02XgS1vg001[S1wg002;Q11O2O1S1xO2S1yf9p,2MDO6p,1TO3f5g02H9S1zg02HUS1{!uT,;Q1WO2f9O3Q1zQ!s@/!wl,!#3;%!sG3?!tm,Q1KfEO1!sJ5A!#37-!sC3C!#35-!sC3EQ!#3'$\!sA5G!~N&b!sA5IQ!}h%f!sA5K!{m,!sA3M!{k,!sA3OQ!{a-!sC3QQ!{W-!sC3SQ!{8-!sC3UQ!{--!sC3WQ!zt-!sC3YQ!zj/!s>,ZQ!zX/g0:nG!ym&`f_f^Q1KfaO1f]fZfRO8!#:L%]fZg02WgS1|Q1w!sp$1O2S1}g02XGS1~!s9%!#6Y%g00<PS20Q1EO1S21O2S2!#5t$!s6$3O4S24Q1|Q1}Q!sa'!#791pO1S25O1S26O1S27O4S28!sY5pg00dWS29O!sv3g0:XlS2:!sz$GO1S2;O4S2<!sj43wphQ10!#<'$=\S2=!s:'IO2S2>Q1Ig02RPS2?n010!s#$20000O4Q1vQ1}O1S2@O3O3O3S2A!s,%BO4g067NS2CQ!#ES'^f[Q!#EP+Q2Bf]f!tF%69=f0!sB-O2S2Dg06:dS2EQ2B!sA-f1g0567S2Fg04cIS2GQ22Q23!uN2Q!w7&=!#6J0!s%%@O1S2H!#8b12IO4S2J!sn31bQ1PO4S2K!s@4\!s@&L!w^6!#=D6=Q26!tC3M!x#+!wa@Q!wN$!s{$FO1!wN1S2NO4Q!wI,O!s,%PO3S2QO3S2Rg01E7S2SQ2G!y}$27Q!s@%TQ!s;'pQ2M!s;&U!s;%Q2:Q2;!s:&V!sO'!ta$2N!s=&WQ1{O2S2XO2S2YO2S2ZO2g04boS2[Q2Sg01MgS2\!wi$2O2Q2\Q1N!ww%O2S2]!s4'!z%$^O2O2S2_g00DUS2`!tB$\Q1b!sb+!sW%!wY%2S2aO!s>$!sO+\!sO3\!sO&b!sO0!ue%!sP/!uw&O2S2c!sz12:!sz2!v4$O2S2d!sz2!v8%!s|1!vL&O2S2e!#;+$4bRS2f!#;>+!xY$vg02YGS2gO1g001;S2hQ!s3%2^9S2iQ11f!{z$jg02_5S2kQ11!sE$bAS2lg02`7S2m!s;'`bS2ng02aAS2oQ2og02aaS2pg02cIS2qQ!sQ&Q2nQ!sG$Q!sB%mS2r!#OO$gGS2s!s1%dXS2t!tt$>O2S2ug02ebS2v!zS$1O2O3S2wg02e;S2xQ2wO4g02fES2yO7Q!t:9Q!t5$Q!t0$Q2wQ!ss&3O2O3Q2x!s?4I!t4%zO4Q2yO7O7g02iX!t$,pO2S2{g02j:f0f2g02jlQ10g02kfS2|O2Q1:!s6%lFf0f!wi$|O3dg02m!wG%If1O3O4S2}i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!t|$!zI%Nf0!v=$S2~Q2~!{`,~!u^$!s1'IO2S30O2O2pB1124f0p,1uO1i257__arith!t6$5O3!z$$_Q!#5E'2PO3O2eQ2ReQ2FQ2TQ2ZQ!}'$!z>$!#?q$!tE&!~S&O2S31Q!|u&3!|G/b!sT,31Q!|f5!sE1!|\5!sF1!|Q4!sE1!|G7!sH1!|:$Q!|55!{{$Q!|'&Q2jQ!{o&Q2l!y~9!z=@w!z&$u!yl&!zjHu!zQ'7!zj+!zT,Q2{Q2}!yO%!yC%!y:%!y232~f0!w`'f0!sr$Q!xs7!xh/32!#7b-!xi'T!xi%UQ2Yg04b8S33!xn/p!#4:%c!xb+4!xb2!sH-!xb$S35!xe2!sH-!xe$S36!xh3!sI-!xh$S37!xk2!sH-!xk:!sH-!xk/S38O2S39O2S3:O2Q33Q35Q3:!s/$6Q39Q2[Q37Q38!y7wu!y70S3;!y:QMO2O3S3<Q2xQ3<!y=Sf0f0O2S3=!y?,MO2S3>Q3>!yB2p!yB,!s$%!yH$4!#=o-!yH'U!yH%VQ2XQ!yC-Q2:!wG&d!yB+?!yB/!sG0!yA&@!yA/!sG0!y@&A!y@0!sH0!y?&B!y?/!sG0!y>$S3C!yA2!sJ0!y@,S3DO2S3EO2S3FO2S3G!yC&@Q3G!s/$AQ3F!s/$BQ3E!yL$CQ3D!yLY!xwS;!xw%H!xw$H!xwQ!xn/;O2S3IQ3I!xn/Q2:!xm3!xo&?!#CK,!xn'V!xn%WQ1{!xn/!#H'%!vx%e!xq+J!#350!sJ1!xt&K!#370!sJ1!xw&L!#391!sK1!xz&M!#3;0!sJ1!x}&N!#3@3!sM1!y$$S3O!y'&PO2S3QO2S3RO2S3S!y'&KQ3S!s/$LQ3R!s/$MQ3Q!s/$NQ3P!y4$OQ2fQ!#I^%!y71g02][!wd$iQ11f2O2f1g02^W!x}$O4!yTm!#BU$!#V9&O3S3T!yY$T!yYJi264__x2!s4$6!uD&!yj0f1O2S3UQ3U!yi,!s+$6f0Q2!#F?%O2!yu3!yw&J!#J00!yz'WeQ1zO4!s$'!wv$Rg06<US3V!#L[&8Q2OO3S3WQ2QO2O2eQ!sB,4Q3WO3!s?$!s=$2B!s@'!#N\&!#NK'2LQ!#Q%$O3S3X!sV-!#PY,ef0O5i272Hx!v$$7i281!s1%8O9Q13Q17f[O2g02Pm!#U~&Hg02LF!#O+&>O1O!#iI$CO1S3YO2O3fXQ!#j^-cfbfaQ1Kfd!#j^,]O3Q1Q!#_4$g00aQS3Zf^!ss%!s:&c7S3[Q15f^Q1Ng00;2S3\!s},dfcfbQ1KfeO1O5S3]O!#HE$!#R;6=Q1c!#Pn13^O4!#`]'!t6+OQ!sn%9!sC5g00f<S3_!sH$g00g[S3`!s3$!sR8i;S3a!sR'jYS3b!sR2g00l7S3cQ3]f^O2!s=-m_S3dQ15!s@%3!s@-o>S3e!sW-Sg00U3S3f!uk$>O1!tL&10fS3g!tL&12DS3h!s3$!wC%O6!#bT4Q1qQ15Q!#b:+!ve-U!vb'!s+2!s%%]!vq,i!s,%j!w13kQ1uf_Q1xO2f^!#b600Q!xf%!vX&_Q1NQ!xT/efdfcQ1Kff!#pL%!xQ$3^O4!sX&`Q!#p{-ffefdQ1Kfg!sU'9!sP+aQ3_!sP,gfffeQ1Kfh!yU%lO1Q3`Q3lO1!sX+bQ3a!sX,!sZ$Q1Kfi!sX%mO1Q3bQ3m!sX%c!sP,ifhfgQ1KfjO1O5fcO2Q!x?%!sH+jfifhQ1Kfk!sH$dO3Q3e!sE,kfjfiQ1Kfl!sE$eO2Q!xR1fQ3g!sU,lfkfjQ1Kfm!th%nO1Q3hQ3n!x`,!|{-2o7S3oQ15fg!#oW,25O1S3pO2S3qp,1pO4S3r!{>,!sV41_O1S3sO2S3tQ1I!{j/!sR%!#Ll'!s@,!#v&$!sl&!#[O$AO1S3uO2S3v!s6$VO1S3w!st5!sZ'!tp%x!t@1!s~6!#\C$!#]`&2S3y!s=$eO1S3z!saF1=Q1X!{$,{O2S3|Q3bg0:aHS3}p,1u!uX&qp,1n!#3|3!|1/!s22l!|-1!s$1S3~Q2;!xG&mflfkg0;@6S40Q1KfnO1O1p,2zcO<!#4#0o!u>:g!t#&2S4!#^v%!s\%!uqA!#sd1o!tx62S42!zQ'O4!#3XF!~f%h!~f%g!~f0S43f2Q3r!u>&hQ!yk&!s6&i!yc,!u,&jQ3vQ3w!sH+kQ!y'&!sF&lQ3yQ3z!s6+mQ!x,$Q!x$6!w7/sfrfqQ!w2%t!w22!t8&nQ!vg,!t'&oQ!v%/Q2!wU'p!#4|2vfuftQ1Kfw!#4M$S44Q3YO2g05iCS45!t3+!s`$44Q3{!sC$jlS46O4!vq;r!vq%q!#6Y0:!sr&r!tT3xfwfvQ1Kfy!#5{%3YO2Q!tL-s!sX3yfxfwQ1Kfz!sX'{O2Q!ta%!#3^%Q2\Q1I!v7&2S47!zY+!#Y_%3wphQ2?O2S48!vt%2S49O!#vP1!wO&Q3u!#p\%S4:!zm%2Sg05_jS4;Q2`!sU%!sR&!sM%<Q2`!t:'1pQ29O!#I3/48p,1p!z[&1Q2SQ!so%!s^+!sG$q!sS%!sj$!y4$!sk,!s_>!#N:,!sT2!sQ4g04]G!sS$g01o\!sU1!s-%S4=!s1'!x_;u!x_%t!|R2>fkQ47Q49Q4:Q4=g0;H@!s`$fyQ1xfx!sU$p,1T!{j,!xM$wQ1IQ1Ifv!w^$p,2gpp,2tpp,2s5p,2s6p,2s7p,2s8p,2s9!#sB$!#s0$p,2Hhfkfmfcfaf]f[fYfgfefWfUfSfQfOfNp,3Hu0p,5Hzimg!s4$1p,3Hp0!s+$1f3f2fqfHfGf@f5f4f?f>frf9Q!$6$,4<!#tW+2g06nR!z@%3S4?!s@,3g05n!vb$@!x]$!#u4,4g00C7!yl+A!s@,5g00GIS4B!#zE&S4C!sD,6g0097S4DO!$+N'20!#:W$4EO2S4FO3S4G!sW,7g00>]S4H!#zT'S4I!sE,8g00AYS4J!#zV'S4K!sE,9g02@aS4L!#y%'S4M!sE,:g00JES4N!#y''S4O!sE,;g00KcS4P!#y,'S4Q!sE,<g02B?S4R!#y/'S4!$$6,=g02C]S4T!#y1'S4U!sE,>g02E;S4V!#y3+S4W!sF,?g02FZS4X!#y;+S4Y!#3Z%?!v[/@!$#w$700O4S4Z!sI&@Q!#?a'4[!s:&A!s]'!#3x'S4\!sB&B!#8t&S4]!#z+$p+01NfC!#t>24FQ3u!#sU+!#M9-@O3O3S4^O3S4_O4S4`p,4HZE2fEfDfBfAf@!$&3$f<!$70$f8f7f6!zd$3f2f1fCQ!#wp,p+01OfD!#ws-4_fbf!#tX$DQ2EQ4_!#wZ/Q2FQ2G!tq%!#sB$4aQ2SQ2G!#r+$!s:&b!s:'\!s:,c!#sj$4dO2!#iV-Q4F!#4t&!up&2S4!#Wa'4f!#Wa-!sR+4e!#iS5!sD0!#s05!sE/!#r|4!sD/!#rq7!sG/!#iO~!#iO2!#\s04EO2O3S4g!#ieM4g!sc&3u!#ie_!#]U$!#3M$h!w{,!#;E%!#iqB4f!yP-!#Vb%4aeQ2FQ4bQ4d!#cN/1b!#:A%a!xx+i!xx0!sG/!#]X$4j!x{0!sG/!x{6!sE/!x{5!sD/!x{8!sG/!x{3S4kO!{I$4jQ4k!y/w!y%11a!y%%lQ2xQ4l!y/Ol!si'PO2S4mO3S4n!sl$n!y5T!y2$1aO2S4oQ4o!y5,o!t+&pQ4p!y8=!y:&i!#3P,!y:'b!y:%c!#cr1Q1\!wJ&b!y:+q!y:1!sG-!y:&r!y:1!sG-!#ci$4s!y=2!sH-!y=6!sD-!y=9!sG-!y=1S4tO2S4!|G$3Q4rQ4u!yI$sQ4t!yI~!yI'[!yI%v!x[$v!yIOvQ!y>%w!sa$w!y>Z[O2S4xQ4x!y>,x!y>&yQ4y!y>?!y@&q!#9V,!y@'c!#c8+Q2SQ4aQ3VQ4^!#by-4_!#bn+4_Q!#bJ'!#;-/!#bJ%!#bD$!#b?&S4zOFpB0000!s+~!s+4i293Hw0!tT$9i2:2M'!s2$:i2;2R!s2%;!#EQ-19Q4<O1Q!#E?'4@!uN&3Q4AQ4CQ4GQ4IQ4KQ4MQ4OQ4QQ4SQ4UQ4WQ4YQ4ZQ4[Q4\Q4]Q!#?F&1!#?FM!vE~!vE@<3Hw!$'F$<!v?%!v9%Oji2=2_H!s4$=i2>2W!zR%>i2?2W!#js$?i2@2W!sd%@O4Q4>ei2A3C80!s9$Ai2B3C7!sR%Bf1f0O2n20!$6|&12!s/&i2C3_H!t,%Ci2D4Cp!s[&Di2E3_H!s3%Ei2F3_H!t=%Fi2G3_H!t7%G!tt'H3Cp!s9%Hi2I3C88!s3$Ii2J3C64!s3$JO4Q43ei2K3Hin!s9$Ki2L2HK!s2$Li2M3CST!s3$Mi2N3FRM!s3$Ni2O2Ww!s2$Oi2P3Wob!s3$Pi2Q2Wp!s2$Qi2R4Wstk!s4$Ri2S3RO!sf%SO4i2T4STD'!}M$T!#O_:^!#O_$]!#O_/Q10!#k7/!#db'0!#k7,_O3!#WT%`Q1N!#dc81!#U4%1PO2f^O4!#IQ+bQ1!$H7-2!$H7$!#gY3s!#d\53O1O5!se/ufc!u<%b!u<0i2U2F1pB112Ui2V2Hm!s2$Vi2W3STD!s3$Wfe!u`0!#lr&Q2|!ua-^!ua+_!ua3!v9'!sW&!ub']!ub/a!t{,S4{!sS+3g0349S4|!ue$g03dWS4}!#jH0!#jK3!#j1$!#`h%4~!s1+50fbQ1xfa!#TA'g035^S51g036AS52Q1BO1S53!t+$!s{+!t22!s5+!#bX4!s+%D!#`G5!s$8S54Q1zg036_S55Q53Q54O2d!ul$7BQ51Q52!#et$56!ta$YO1S57Q1zQ55Q56Q57!sU$S58!sS$6Q1I!sC,1I!sC&9!sp'mO1S5:Q3{!sK':Q3{!t?&;:lg0;<Zg0;>Hp,2Hhg03=>S5;Q11f`!wm$:Q10Q2=Q1;f0Q1HO2Q1;!tA$HO2O2S5<Q4}O3i2X1z!|p$X!s\$1Q2S!sb+!#3|$!sN$Q19!xn%f2f1O3O1S5=pB1000!s@,1f!$TG%!se'2f1!se&!sQ%S5>Q5=!sF,3f2!sF0g08Rg!tC%f0!#5C/0!#5C&Y1y!t|$Y!s+$8S5?!u,&5>!{f$Y!s+$8S5@f0Q1;fa!uf$S5A!uq$1Q1|Q2gg02Z3g02Z_!$?N$[HS5B!s1%\!s'$PS5C!#T/$5f!$L?$5fZ!v;$0!}['!sW$Q5CO2O3O3g02\oO2!#Ay&O3!#A{5g02_S!#@{6g05g;!#B>Uug05:M!#B=&IO2!#AO&6S5Dg02feQ2oO1Q5DO8!#Aa@S5E!yJ'1f0!$Sj$2f!xN'!xK%!s<1!s++!sd$F!w3%b!w3&Gf`!#~7+i2Z1H!s3$Z!#5~%WO2S5HfVO6g04ma!#vN7!~h,!~e3!|-$!~S/!#mX1=!s%F`O1!s$IS5!}Z+3Q5!}Z%Q!}Z,ZO1S5JQ3s!sK'JQ3s!}Z'Iog0;K]g0;MK!#a9$3O@OD!#8c5!$Q?$:`iS5K!tn$>O!$'C,S5LQ50!$NJ%!sG/!$[@-!sE6!$Zr&!sA6!$Zp&!sA6!$Zn$!s?6!$Zl$!s?6!$Zj$!s?6!$Zh$!s?6Z!s?;!$Zd&!sA6!$Zb&!sA6!$Z`&!sA6!$Z^&!sA6!$Z\&!sA6!$ZZ'!sB6!$Z^'Q1I!$Rj0!s4Z1!s4f1!slh001S5M!s71Q1u!}7$O2S5N!}<&!#?v&e!{1:!vN-g02:iS5OO2S5P!{+84D!{#;!#gE'!sA6J!{#<4B!{#9g02<G!{%9g00Ek!{'9g02=e!zl9g02?C!{/:!#hj'!sA6N!{/<!#hb'!sA6R!{/<!#hZ'!sA6V!{/=!#hR+!{/k!{Yg!{/nQ!{/2!z}G40!zb$!vA%O2!sZH1s!#{y62:!#{y+!$/o$!t&$!#{u'!t3U!$0f150!#JR/!skY!#I]'!sp@pB012U!s+$V!s+$W!#K%84}!#K%Q!sW%O!#K%3!#Jr$!sD$3Q!#Jm%Q2|!#>b2!#>/'!$5f35R!#>tC=!sn1=!s84^O!#>T;O1S5S!#>V,S!#>1&AfQ58!#>^&:Q3u!#I2,u!sK'BXg0;DFg0;F4p,2HhQ!#I,2g0;GbS5TQ5<O1Q2|O3!#Hp&0!#Hm+5Tf0!sD&!s8%f1Q4}O3S5U!#C?,0f0!#I6%!s['1!sy+1000S5VQ5U!sD,2!sD0g0;O9f0O1!#H]:[1!#Tt$[!se$VpB112[f0Q2=Q5AQ1IO2Q5?Q5@f0Q5GQ1IQ5EQ!#D\&cQ1HO2fa!#DY+!#DT$!s6&ZQ!#DR$f3!#Aj;Q5LQ5RQ!#:R3!#:HMP!sg$!#32ZR!#32}R!#32mR!#32h!}f%!#32Qn0112[01!#8+$fYfXfOO3i2\4EXIT!xY$\i2]4TW64!s4$]!t\Abfaf`Q1Kfc!#Y,4]!#Y,$\!tb0S5WeQ!s&-i2^3HAG!t:$^i2_2HP!s2$_i2`3HB!#ce$`i2a3F1!#^4$a!sF$ai2b3F1!}B%b!s9$bi2c3F1!#_I$c!s9$ci2d3F1!#_O$d!s9$di2e3F1!#_B$e!s9$ei2f2F9!s8$!$fn$fi2g2F!#_Y$g!s8$gi2h2F!#g2$!$ea$hi2i2F6!s8$i!s8$ii2j2F!#g\$j!s8$ji2k2F!u-%k!s8$ki2l2F!u,%l!s8$li2m2F!u+%m!s8$m!s2$U!s2$Ui2n2F!t|%n!s8$ni2o1F!s7$o!s7$o!$6$61sQ1tQ5OO2Q!%$l3S5XeQ5Xei2p2Hw!sj$!#a%$_i2q6Hreach!s6$q!s+$!yQ&!s+$`i2r3Hrc!s3$ri2s1!t{%si2t2!s=&ti2u1!#a_$ui2v1R!s1$vg0;QF!tn&!yU'4f3f2Q1Kf5!#:K+!#8t'f1O6ei2w4HAG!uw%wi2x2M!t4%xi2y2W!s>%yi2z4cout!s4$zi2{3c!#d?%{i2|4sit!{r%|o").
Qed.

Lemma u2_kw : forall (site : bool) cin cout W0 Mc,
  0 <= cin <= n -> 0 <= cout <= 262144 ->
  framed (fun X => mpostL R_segs Mza X (fp_u2 wph)) Mc ->
  KW (cxc wph cin cout W0 (ra_site site)) fin MD T Mc.
Proof.
  intros site cin cout W0 Mc Hcin Hcout HAG0 R M st rv lf cf Hw0 SI Hc Hmd. intros.
  match goal with HP : mpostL R_segs Mc M _ |- _ =>
    apply fp_call_u2 in HP;
    pose proof (framed_mpostL_trans _ _ _ _ _ _ HAG0 HP ltac:(intros x Hx; eapply ranges_within_outside; [| exact Hx];
                unfold fp_u2; cbv [STATE_SIZE WIN_SIZE]; ranges_within_tac)) as HAG end.
  unfold cxc in Hw0; icx_cbn. clear HAG0.
  pose proof Hw0 as Hw0'. rewrite Hw0' in *.
  eapply (HZW R M cin cout W0 (ra_site site) st rv lf cf);
    first [ destruct site; [left | right]; reflexivity | exact HAG | exact Hw0 | eassumption
          | match goal with |- ?G => idtac "KWSIDE" G end ].
Qed.
End Handlers.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma pcall_step : forall B, PCALL B -> PCALL (B + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_S_ZA ()) [] "#,,3p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g000]S10g0;S2S11f0O1g02kFS12g0000Q1!s8$02`S13g004=S14Q10Q10pB1!sG%!s2+g0:]mS15p,3wphg03c7S16f2O1g01JSS17!s2%;3jS18!s2%:dUS19f5O1O5g0;Tdg0:h8S1:f0f3f2f1O4g01TJS1;g0;7LS1<f4!ta$:US1=f9g00EMS1>g00>8S1?O1O2O2g0;5Yf7!t0$l_S1@f3p,3finf6f5f4f7O6g00YWS1Ag00QfS1Bp,3Mzaf8g0:fFS1C!u<%O1O4p,4H!uG$:W<!s<'f5Q1:Q!ub'Q16f9O1Q17!s,%8!s,%9f<O1O5f9f8f7O4g00\iS1Dg00^MS1Eg00_oS1Fg019k!sr0:!sr%!s,$8!s,%9f=O1O5S1Gf:f9f8O4S1HO1Q1EQ!sh$;IS1IQ1Gf:O2O1!s:%>FS1JQ!sX,!v:'13bS1KQ1Bg015DS1Lp,2fx!s6$;VES1Mf=!wz$8LS1Nf<g02XgS1Og001[g002;S1PQ10O2S1QO1S1RO2f;p,2MDO6p,1TO3f0Q1HQ1I!uL0;!uL%!s,$8!s,%9f>!v@$;O2Q1J!sT0<!sT%!s,$8!s,%9f?!sT$<f;f:O4g0;X6!sW,=!sW%!s,$8!s,%9f@O1f=!sW$9O9g01MgS1Sg00DoS1TQ1<!vt$2Q14!x=30!st%!s,$8!s,%9fB!tM$0f>f=O4Q1;Q1<f1O1Q1=fEQ1>Q!z='Q1@!ss0!wX$!{d$Q!{_%Q19fDO1O5!zT&2f@f?fBO6g01E7S1UQ1SQ1TQ16f3O1O2S1VQ!s;&!s8$p,1nO2S1WQ!sQ,7!sQ'X!s;'!s8$Q!|&$<nS1YQ!s%W?O1O1S1ZO1S1[O1S1\O1S1]O1S1^!sA%_!s,%`O1!s$,S1a!s,%bO1S1cO2S1d!te2!t~+e!u;+g05>US1f!s@'g!s@'f!u@&!tf+g00=SS1h!tq/iO1S1jO1S1kO1S1lO1S1mO2S1n!t//@6S1o!t/'p!s@$;Q!s8%g02LFS1q!t7'!s~&r!tN&O2O2S1s!tb0g02LcS1t!sY$!v=$u!w{+O2S1v!sT%g02M@S1wQ1c!uo-xg00MAS1y!s7'z!t&'!s8$Q!vV%{!s;'w!s>+xO2!sm-|!sG$!t5%0<PS1}!xHIYQ1b!wz/!x$'~!s1+20O1S21g06LjS22!t?%Q1;Q!s2%Q1>Q!sI%3!ud$24Q1Ug00DUS25g007<S26Q10g01ERS2!xf&TO3Q!s=$Q!s8'}!w1%3O2S28!uC+!wu$6c6S29!tG-9!xx3!s%~!uR%:!vB5!s$SS2;!v?%<!uT11b@S2=!uT-=!vu+:O1S2>!s\%?!s\2gFS2@!s\-!s2$Q!sT'A!sT2`^S2B!sT-B!sT0C!w62TMS2D!sT-D!sT0E!sT2UlS2F!sT-F!sT0G!tX2NCS2H!sT-H!sT0I!sT2QGS2J!sT-J!sT0K!sT2RhS2L!sT-L!sT0M!sT2OeS2N!sT-N!sT0O!uY/WKS2P!sQ%S2Q!s@&!s8%g00X5S2RO2S2S!{a$2I1S2Tp-0g06QOS2U!s~$!st'f0O2S2VQ1Sf0Q2R!t;%Wg02HUS2XQ2Xi201xi211on011200003101210000S2YQ1UQ!t,'RnS2Z!u,%WQ!sd$!sZ8[!uB/NKS2\!uB']!s@/OmS2^!s@'_!s@$0!t<$VQ1;f0g00VT!t~%`!uE,Cf1!sW%aQ1;!s4%!}P$aO1S2bO2O2!#DG$i221ipB1122!s}1!u{+c!s{,B!s{%Q1;!s1%!w\&!sp%!sk%O!s$b!t8%Q!#Dy$O2S2!#:9'TQ16f5!tN%S!s2&!#<Z$O2S2ei233Hnn!tT$3i244RNG_!s4$4i252EM!s2$5i262MB!s2$6i272AI!s2$7f>!#GU$!s%B2TQ2T!sJ@!#@9/g02JfS2ffFfEfDfCfBfAf@f?f>!#A0%:!#EW$!#Fy%3f2f1f0OGS2gO1S2hQ17Q!s1%iQ18!s1&jQ19foO1O5Q2gfkfj!#@~&Q2ffG!t9OOGO1S2kQ1=fr!#AZ=Q2ffH!t$OOGS2lO1S2m!u7$!s1$n!u7$!s1$oQ19fq!#BA+Q2lfmflfoO6!x[/Q2ffI!tGOOGS2pO1S2qO2S2r!~n'q!#Bp%2s!t+-7Q!sQ%tO2S2u!sQ't!#=n$2v!s7,!sH%w!sa-f!sa&xO2S2y!sP'xQ1mO2S2z!sP-o!sP&{O2S2!#>I$;Q2{Q1qQ1rQ2x!zy%}!si-tQ1uQ2q!s?%~!sq'wQ1c!tW%30Q1y!s|%31O2S32!sJ&3!#?y%33!s[,31Q30O2!s`&4!s?$!t8%1Q22!sl&5!#6e$35Q!#>h%3!wK$25!#>G'!sO&7!#>]-37!#>Y/3!#>Y/Q29!sZ&9!t'&9Q!#<T%3:!sO1=!sO&;!sO&;!#87&3!#<}/Q2@!sO&=!sO&=!sO+>!sO1B!sO&?!sO&?!sO+@!sO1D!sO&A!sO&A!sO+B!sO1F!sO&C!sO&C!sO+D!sO1H!sO&E!sO&E!sO+F!sO1J!sO&G!sO&G!sO+H!sO1L!sO&I!sO&I!sO+J!sO1N!sO&K!sO&K!sO+L!sL-P!sL&MO2S3N!s?&3MQ2RO2S3OQ!#:a&Q2U!sP$!#:]?3P!sV-Z!sVFQ!tX-\!sV$O2S3R!s<-^!s<+S!s<$0Q!#:q-p!#:q%3TQ1;!s4%Q!#:i-!#:d+!#:R-o!#:R+o!#:R~T!#7#%J!#4bNOG!uH%UQ1D!#V,$!u+&HO2S3VO1S3W!s>+fH!#4w%3XO1!sT0GO2O1S3Y!sQ,G!~l$!sM-fG!sL%!s^0E!sI1EQ1m!sJ4F!t&%Z!s;';fF!#4n$!sd$!sf3tQ1ufH!s?2!#4o$fGO2S3[fD!s[1D!tx3Q1wfDQ3[O2!u$-!sB'21fJ!#Y;%Q1;fJ!#4c$!xN$!sI$!#4e&fI!#4\,fI!#4[-!sx21TfC!uY%\!s{&C!#4[$!s{'!sO-B!tI-B!y_%!x,$]!sO3A!sO-A!sO-^!sO3@!sO-@!sO+!sL3=!sL-=!su-_!sO3<!sO-<!sO-`!sO3;!sO-;!sO-a!sO3:!sO-:!sO-b!sO39!sO-9!sO-c!sO38O!w4$d!sR&8!ul1!sL'7!sL%e!s;+f7!#Eh$!y?'2Tp-0f?!#3y>O1S3f!sU0>!sUA!tP06!tP%g!s;05!tP-!#4M1r!#3o+r!#4J9!v?&!#4O0q!#5,&hQ1;!s4%!#4R61O2!s$aQ1UQ3VQ3XO2f1g02H9S3iQ2X!tU&IO2S3jQ!s9'fK!#3s$Q!sJ/L!s6-fN!}o$!s6,PfP!sU2!s6/fRQ1m!sF2U!s6,;fW!#3\%V!tz$!s]+X!#3Z%[!s=0!#3X%\O2fY!sT/[!tb1Q1wf]!sR&`O2O2f`!sD+!sJ+21ff!w}%gQ23!sF+!#3P'h!#3P-h!#3P-!sp31Tfe!sp%fQ2;!sF8h!sF%i!xP$!sF6k!sF%l!sF;n!#:h%!sF;oO2S3kQ1;fp!sI$S3l!sL6r!sl%s!sl;u!sF%v!sF;x!sF%y!sF;{!sF%|!sF;~!sF$p+01@!sI/!sC$p+01A!s9-p+01C!~Y$!s9&!~$$p+01M!~'?!sS3N!#@&@m!tQ3H!td5!|0$n!s<'!~[0p+02H!}~'o!uR%!s7%!#@0?!sQ3>!sQ710Q1Og02YGS3pO1g001;S3qQ!s3%2][S3rQ10g02^9S3sQ10f2!~A&^WS3tQ10O1O4S3ug02_5S3v!#s@%2_SS3wg02`7S3x!s;'`bS3yg02aAS3zQ3zg02aaS3{g02cIS3|Q!sQ&Q3yQ!sG$Q!sB%mS3}!tU%dXS3~!u,$?O2S40g02e;S41Q!s<&!#f<%2S42O4g02fES43O7S4!s3$eS45Q3zO1Q3w!t:7Q!tQ9Q!tL'ebS46!t6$TO2Q41Q40O4Q!t/%7Q!t&&g02bAS48!sp847Q44O7O8O8g02iX!sK,{O2S49g02j:f0f2g02jlS4:Q12g02kfS4;O2Q26!s6%lFf!wP$Q4;O3dg02m!x=%Tf1O3O4S4<i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x2!s4$<!y?'Sf0f!#Xp&Tf!w'$=!#9a+2O2S4>Q1Sf2f3!z&0!z0';!s+$<f0p,1np+01ap+01Ep+01GO4i2=7__arith!ta$=!tK$4i2>3F4!tf%>!s?$>i2?3F40!s9$?!s9$?i2@3F39!s9$@!s9$@i2A3F38!s9$A!s9$Ai2B3F37!s9$B!s9$Bi2C3F36!s9$C!s9$Ci2D3F35!s9$D!s9$Di2E3F33!s9$Ei2F3F34!s3$F!sF$!s+%Ei2G3F3!ty%Gi2H3F3!v`%H!sF$!s+%Gi2I3F2!ty%Ii2J3F3!uA%J!sF$!s+%Ii2K3F2!ty%Ki2L3F2!uA%L!sF$!s+%Ki2M3F2!ty%Mi2N3F2!uA%N!sF$!s+%Mi2O3F2!u4%Oi2P3F2!u4%P!sF$!s+%Oi2Q3F2!u4%Qi2R3F2!u4%R!sF$!s+%Qi2S3F1!u4%Si2T3F2!u4%T!sF$!s+%Si2U3F1!u4%Ui2V3F1!u4%V!sF$!s+%Ui2W3F1!u4%Wi2X3F1!u4%X!sF$!s+%Wi2Y3F1!u#%Y!s9$Yi2Z3F1!tl%Zi2[3F1!uT%[!sF$!s+%Zi2\3F1!uG%\!s9$\i2]3F1!u#%]!s9$]i2^2F!uF%^!s8$^i2_2F!t}%_!s8$_i2`2F!uD%`!s8$`i2a2F!t{%a!s8$ai2b2F!uB%b!s8$bi2c2F!u-%c!s8$ci2d2F!tx%d!s8$di2e2F!u?%e!s8$ei2f2F!u'%!}r%fi2g2F!u&%g!s8$gi2h1F!s7$!|9%hO4!#RG+!#]r$K!#P:NOGO1S4?!~9%4?!#d#'4@e!t4$!u%%!uA%!uY%!uq%7i2i7t_wnext!s7$ii2j7t_whav!s`%ji2k4t_nx!s4$ki2l7t_s!sE+li2m7t_ndis!sg%mi2n6t_nlen!s6$ni2o7t_ncod!sX%oi2p4t_db!s4$pi2q4t_l!s4%qi2r4t_dc!s4$ri2s4t_l!s4%si2t7t_extra!s7$ti2u8t_offse!tJ%ui2v8t_length!s8$vi2w5t_r!sG&wi2x5t_ou!s5%xi2y6t_bits!s6$yi2z6t_hold!s6$zi2{6t_c!sV'{i2|5t_ci!uQ%|i2}7t_flag!sf%}i2~6t_la!v&&~i306t_m!uq&30!#fgRn011220101G113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i!t7$7f3f0O5!z//f>O!#jX+>!#jX+!$&=JC!$&=%?f>!$&=2F!$&=SE!$&=/Af@fC!#fy%!$&%$!$%q$!$%b$!#ln$!$#n$!$#Z$!#~q$!#~]$!#fQ$!#f,$!#eP$!#}%$|Q1UQ2!}%$!#zU$!#x,$!#wU$!#w,$!#v]$!#v5$!#ue$!#u=$!#tm$!#tE$!#su$!#sa$2S!s+$!#rG$[!s+$]!s+$!#qI&!#Os-D!#Os+D!#D5C!#qZ-2!#]4t2dQ2!$'N+Q17f6!xz+!s2$!#Yx$2i314H!{a$1131!#pW$!#pO$!#pI$!#pC$!#p=%?Q10!s%E!#p=O2hQ2iQ!#oE$p!#oE&lfk!z-%!#ne$s!z&<2mQ2nQ!#mr$r!#mr0nfmfp!yw%!#m+$!#lx$!#le$!#lZ$!#lO$!#l<$!#l1$!#kv$!#kc$!#kP$!#k2$!#k#$!#jl$!#jI$!#is$!#iP$!#i,$!#hb$!#h?$!#gt$!#gQ$!#g-$!#fc$!#f@$!#eu$!#eb$!#eW$!#e,$!#d[$!#dK$!#d;1!#U~/!#J{>!#dU-!ylu3UQ4@!#c=+3j!#Y5,fI!#3e%!s9$!#cI/!#nd$4A!sT/HfH!sR+!#bF'SfF!#bm,!#cb+;fG!#V$%F!tX$1!sW0tQ1ufI!s?2!#UX%HO2S4B!#c{5!#b^4EQ4BO2!te,!sB+21fK!#^#,K!#b^;J!#V4-J!#b^@D!sx-D!#b[2!#bu-!#^g,!#bR$!#b/4>!sr->!sX1_!s+$`!s+$a!s+$b!s+$c!s+$d!sm+f8!#_P6@!#^yD!#_S$!#`B$!#^v+!#5o0t!#5o+t!#^dNs!s^,s!#^a~Q3VQ4AO2f!#UU/fJ!#Ue,fL!#^Y5M!sG/O!#^Y1QfQ!sU2!s6/fS!#^Y4V!s6,;fX!{W&WO!#^Y/Y!{U&\O!#^Y5]O2fZ!sT/\!#^Y4^!sR&aO2O2fa!sD+!sJ+21fg!w:%h!#^Y7i!{K/i!#^YA!#_K+!#^Y8i!sF%j!#[{:l!sF%m!sF53kQ!#]}7p!sX%q!sx;s!zF&!sF;v!sF%w!sF;y!sF%z!sF;|!sF%}!sF:p+01@O!#^H&A!#^H7B!s9-p+01D!#^H-!#]L'!#]|'O!#^QE!#]Y+!t3'!{C-!#]l3J!#]l%4C!#]A%J!#9oC!sQ3!#]l8OQ3pO1Q!#]_%Q!#]O$1O2Q!#]6%!#[EVQ40Q41Q!#[F%cO2S4D!#[C'EQ!#\GA!#[e+Q!#[`=E!#[`$Q49Q4<pB2128!s+$9!s+$:pB012;!tN$Sf!tS%Q!#Yy$!#Yo%!#BK%!#Yp4f0!#Yf'Ap+01CO3!sy$!#Y[%!s+$!#YT%!s2$!#YM%!s2$!#YF%!s2$!#Y?%!s2$!#Y8%!s2$!#Y1%!s2$!#Y&%!s2$E!s+$!#Xt/!s8$G!s+$!#Xf/!s8$I!s+$!#XX/!s8$K!s+$!#XJ/!s8$M!s+$!#X</!s8$O!s+$!#X-/!s8$Q!s+$!#Wx/!s8$S!s+$!#Wj/!s8$U!s+$!#W\/!s8$W!s+$!#WN/!s8$!#WG%!s2$Z!s+$!#W9/!s8$!#W2%!s2$!#W'%!s2$!#V}%!s2$!#Vw%!s2$!#Vq%!s2$!#Vk%!s2$!#Ve%!s2$!#V_%!s2$!#VY%!s2$!#VS%!s2$!#VM%!s2$!#VG%!s2$!#VB67Q2ffL!#VDN!#VB$FO!#VB$F!zH&!#Qp$!#Wu$!#VD;!s+$i!s+$j!s+$k!s+$l!s+$m!s+$!#S9$o!s+$p!s+$q!s+$r!s+$!#SF$!#Tt%!s+$v!s+$w!s+$!#Vz$y!s+$z!s+${!s+$|!s+$}!s+$~p!#Sh~!#ShM;f:f8f4!t,$!$9g-7f?!#Mn,?O!#Mn&g0;Ym!#Rp+@O1Q17!s,%8!s,%9fCO1f7f1f0Q12!#T>2A!sW%!s,$8!s,%9f0O1O5!ux%O4!#S{2B!sX%!s,$8!s,%9f1!#S{,B!#S{'!$7N'19!$`D%ZOS4G!$7O'!s=+\>S4HO3O2!#Os,7fC!t{3!uT7Q4;!t|$@!#V<&@!uVD!sY&!t}&A!$Y9+4bo!th+!sK$Q!t{0!s9&HO3Q4:Q10Q4GO2O!{=%!{7%7!u$Gg03dWS4I!u,UI!u,;8!tr-I!u,5I!u,2H!u,3i321bn01132000!{7$f<f9O2O9g01n;S4Jg01o\!uRD!#Zi$O2g02V>Q!$dK&Q!$dD+g0;[d!s3%f8O!#qZ$mQQ13Q1A!sV+f0!sX-O4i331M!}W$3!s>/2!#P/+!ua$g03`4S4KfDg0097S4LO2p,1uO3O1!sN/Q!sI&GIS4MO2Q1=p,1u!$Uq0hQ1jO1S4N!$T:'2S4O!sp:2<GS4P!sp7l!sc,Q!tU;EkS4RO2!s\$h!s%~!$]+%4S!$VY%4T!$Vn4!s$GS4U!u~;=eS4VO2Q1T!sH;?CS4W!sH@@aS4XO2p,2s5!vQ;>]S4Y!sJ$gp!sJ;AYS4Z!sJ$t!sJ<JES4[!t:%6!sJ;KcS4\!sJ%7!u&;B?S4]!sJ%8!sJ;C]S4^!sJ%9!sJ;E;S4_O2p,3s10!sK%!sH2FZS4`!sH&1O3!#QL@Q1KQ1BQ!$km+Q1MfEO1Q1NfDQ1RO2fC!$kD0<!#Ij&!tB'EQ!|T,!sB3GQ!|M$4O!sA5IQ!{v$4Q!sA5KQ!{T$4U!sA5MQ!yT+!sA3OQ!yM+!sA3QQ!yF-!sC3SQ!y?-!sC3UQ!y8-!sC3WQ!y1-!sC3YQ!y&-!sC3[Q!x{-!sC3]Q!xt-!sC3_Q!xm/!s>,`Q!xc/g02Pm!sC&2;!$Nn%1>Q1^!x}$3p,4HfinQ1!$Z#012DS4a!#7h/aO1Q17!s,%8!s,%9fdO1O5S4b!#d5&!#Nn&!#9m$1!#Xw%!s5,!tI$_!sT%S4c!$,84g02WgS4dQ3pg02Z3g02Z_S4e!sA%[HS4f!s1%\1S4gQ4gg02\PS4hO!t;%!sP$Q!sK$Q4gQ!s>$2!s6'hO2O3!v2$\oO2!#O`&O3!#Ob+u!#O[^g02gGS4i!t:$!w8$!$ghMhQ1[!#6JBjO2!t#X!s/$4SO1S4kO1S4l!t7CmO2O3Q41Q42!#Ql%Q!$/2]Q!v1&!u3/`O1S4nO2S4o!t8&0!t84!syF!v';!#:f'!s25!sG+!#;%%pO1S4qO1S4r!v3AsO2Q4D!t|$g02hQS4t!tR$0Q4oO3!u4&!#T@D!s+$!$/M+Q1=Q4jQ4mO2!$/V'=f2Q4n!s7/Q4s!#Tp$1w!sB&!$/Y@2zcp,1up,5Hzimgp,3Hu0O4!tV$=!sy%g0:XlS4u!s~'p,1ug06KLS4vO2O2e!sM'0f<S4wg0:aHS4x!s}%1pp,1qp,1nQ!sh$!#3,=g0;@6S4y!#35&1!tl$O<S4zO1g00g[S4{Q4z!#32$wg00;2S4|!s8$Q!tY0Q4wQ4bO1Q4{!s-$!sV$Q4|!s;&!sQ$S4}eQ4}!#L'5c!tg%!s,$8!s,%!#L'&cfbfa!#G~4d!sX%!s,$8!s,%!#L'0d!s`$eO6Q4J!}ILhQ1\!z#A~!tT0e!tT%!s,$8!s,%9f2!#G`$Q!#7]/Q!#7X1g!s`%!s,$8!s,%9f4O1O5S50!#7X%!#7&2!w-'50!w-%!sO%!w-&!s;%v!#>m;5O1Q1Nfj!#>m$i!#>m/i345OBLOWpB1134i355Hfin'!s5$5i362CX!s2$6!#O=/e!x53b!uK%!s,$8!s,%!#O='bfaf`!x65!xh7!#O=0!xo$fd!x7%!wF2!xt7!sd&!wGCf!sa%!s,$8!s,%!sa'S51!wHC1!wH&1!wH/1!wH+g03e7S52!wG,>!yy-!#5?-!#5i1k!z$+53!s/'4!z@055fiQ1Rfh!x0$p,1Tg035^S56g036AS57Q1]O1S58!#KO,!t=2Y!#6q,]O1!s$9S59Q3ig036_S5:Q58Q59O2dO3S5;g03fZS5<Q56Q57Q1iO1S5=!t?$jO1S5>Q3iQ5:Q5=Q5>!s[&?!sS$=Q1r!sC,1r!sC&@!sp&4qO1S5AQ1T!sK'AQ1T!sK&Bg0;]Yg0;_Gg0;a5p,2Hhg03=>S5CQ10!#Nr$0!{e6=Q55!tl$ZO1S5DO2!{q%4dQ1Qg02XGS5EQ1P!sc$h!uE&FQ1=f!$Cg$O4Q1RO3O2S5G!|I471zpB0137Q!tSB!#421hQ54O1S5HO1S5I!w<,J!tj-Q!te+5Ff0!tU-K!tU2!tP'!z0,5Jfi!sk5p,1u!sm&S5L!y[-!wF$!yI=5FO1S5M!y83N!wl'8Q5N!wl&OQ!y-&!x~$!s_%P!x~-P!sN&Q!sK'T!x~-!xY'RQ!x\$bcg0;dQg0;f?!x\&4maS5S!|g8!vd,!uq54qQ1TO4Q5LO3S5T!up?!#@'7!s%J!sS$!#T?+S5U!vQ1!s$?S5V!vm-V!v$$!vg,1?O1!vG-!$-^&!vL$W!|L'NO1S5X!w>$UO1S5Y!sX'XQ5Y!sS$g0;gmg0;i[g0;kI!vs&;m7S5Z!vs&!#:D@!#YS05H!u6/[O5S5\!#7^$!v~+f2!t3$f1f0p,6MEMCPYp,5ADLERp,6A_HEADp,8A_DICTID!s:$DICT!s/$TYPE!sC$TYPEDO!s1$STOREDp,7A_COPY_!sO$COPY!s9$TABLEp,9A_LENLENSp,:A_CODE!s3%6!s?$_p,5!s/$!sx$LENEX!t?%DIST!sd$DIST!s;$7A_MATCH!sX%I!s8%CHECK!sb'GTH!z051!$Q8$Q5[O4Q5TO3S5]fhfgfffef4!#`P%!w&%O2S5^!s8'7!s8'_!s8%g0:kBS5`Q5\fg!#9S$567S5a!#PH$g007VS5bfiQ5]!z?$?O1O3!#U@$S5!$8I$6!~\$!sJ&5F!sE,d!sE54qO3Q1!t~$e!sD5!uL&O3S5fQ5[O3S5g!sL6ZO3S5h!#T]%S5i!sI6iO3S5j!#Tc%S5k!sI6h!#7W%lO3S5mQ4OO3S5n!sO6jO3S5oQ4QO3S5p!sp85lO1S5qO3S5rQ4UO3S5s!sO6kO3S5t!uv&u!v<6NO3S5v!sG&w!v|6MO3S5x!#Wm%S5y!t\9FO1S5zO3S5{!#WA%S5|!w58!#;Y$}O3S5~!#WO%S60!th6rO3S61!#WU%S62!x'9hQ4pO1S63O1S64O3S65!#Wk%S66!tz8!sQ%!tE$8!#Wy&S69!tM3lO3S6:!#X&&S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2!#<K0!tI$f!s5$!#;B'!|;$!s8$2S6KQ4Kfi!{u+2S6LfSO6S6MQ5aQ5dQ6JQ6K!s2$eQ6I!}2'TO2S6N!s=$gQ6H!s=&5[O2!s:$iQ6G!tW'2gp!tX0!{P$!tY12gpO2!tW&ZO2fEO6S6O!sp$kQ6F!sp+t!sp2t!sp5t!sp,iO2fCO6S6P!sp$nQ6E!sp%Q4O!sn-!|<$!sl/Q4O!sj'5lO2fQO6S6Q!sj$pQ6D!sj'Q!sj0Q!sj3Q!tV+jO2fOO6S6R!sj$sQ6C!sj'U!sj0U!sj3U!tV+qO2fMO6S6S!sj$uQ6B!sj&1T!sj/!#@q+S6TQ6N!tQ&kO2fKO6S6U!se$wQ6A!se,!sO-4NO2fIO6S6V!sO$yQ6@!wD+s5!wD1s5!wD4s5!u$+MO2fGO6S6W!sp$|Q6?!sp,6!sp26!sp56!sp+zO2fAO6S6XQ5aQ60Q6>!sp,7!sp27!sp57!sp+}O2f?O6S6Y!sp$2Q6=!sp,8!sp28!sp58!sp'4rO2f=O6S6Z!sp$6Q6<!sp,9!sp29!sp59!sp'64O2f;O6S6[!sp$9Q6;!sp'3s!#YV$!sq+!#3Y$!sr1!s:$!ss'7O2f9O6S6\!sj-1!sj31!sj61!uQ+lO2f8O6S6]O4!s$CQ1UQ!#<$$!#;g$!#;O/fQ12!#=,$`iS6^!#=~'!#;`&2S6_Q5[!sL%Q!sG/!#4;&!#4t$!sE4!#i9$gp!sA6i!#iT%!sA55lO2!~W$!sZ4jO2!~+$!sX4qO2!}Y$!sX4kO2!}-$!s?34N!s?:5M!#kv%!sA6z!#k:%!sA6}!#k8%!t86r!#k6%!sA564!#k4%!sA67!#k2&!sx6l!#k6&Q1Tn010!s#$20000!s4Z1!s4f1!slh001S6`!s71O3!zi-h!v--Z!z_/a!z_1Z!zZ<Z!zU8Z!zP8Z!zK6Z!zF6Z!zA6Z!z<6Z!z76Z!z28Z!z,8Z!z$8Z!y{8Z!yv8Z!yq9Z!yl~!yl~!ylOb!yl>j!v%-i!yl/c!yl1i!yl<i!yl8i!yl8i!yl6i!yl6i!yl6i!yl6i!yl6i!yl8i!yl8i!yl8i!yl8i!yl8i!yl9i!yl~!yl~!ylOd!yl>m!v%,5l!yl/e!yl05l!yl;5l!yl75l!yl75l!yl55l!yl55l!yl55l!yl55l!yl55l!yl75l!yl75l!yl75l!yl75l!yl75l!yl85l!ylh1!yl~!yldf!yl>o!v%,1j!yl/g!#4Z0j!#4Z;j!#4Z7j!#4Z7j!#4Z5j!#4Z5j!#4Z5j!#4Z5j!#4Z5j!#4Z7j!#4Z7j!#4Z7j!#4Z7j!#4Z7j!#4Z8j!yl~!yl~!ylOh!yl>r!v%,5q!yl/i!#4Z0q!#4Z;q!#4Z7q!#4Z7q!#4Z5q!#4Z5q!#4Z5q!#4Z5q!#4Z5q!#4Z7q!#4Z7q!#4Z7q!#4Z7q!#4Z7q!#4Z8q!yl~!yl~!ylOj!yl>t!v%,1k!yl/k!#4Z0k!#4Z;k!#4Z7k!#4Z7k!#4Z5k!#4Z5k!#4Z5k!#4Z5k!#4Z5k!#4Z7k!#4Z7k!#4Z7k!#4Z7k!#4Z7k!#4Z8k!yl~!yl~!ylOl!yl>v!v%,4N!yl/m!yl04N!yl;4N!yl74N!yl74N!yl54N!yl54N!yl54N!yl54N!yl54N!yl74N!yl74N!yl74N!yl74N!yl74N!yl84N!yl~!yl~!ylOn!yl>x!v%,5M!yl/o!#;H0M!#;H;M!#;H7M!#;H7M!#;H5M!#;H5M!#;H5M!#;H5M!#;H5M!#;H7M!#;H7M!#;H7M!#;H7M!#;H7M!#;H8M!yl~!yl~!ylOp!yl>{!v%-z!yl/q!yl1z!yl<z!yl8z!yl8z!yl6z!yl6z!yl6z!yl6z!yl6z!yl8z!yl8z!yl8z!yl8z!yl8z!yl9z!yl~!yl~!ylOr!yl>~!v%-}!yl/s!yl1}!yl<}!yl8}!yl8}!yl6}!yl6}!yl6}!yl6}!yl6}!yl8}!yl8}!yl8}!yl8}!yl8}!yl9}!yl~!yl~!ylOt!yl=61!v%,4r!yl/u!#B60r!#B6;r!#B67r!#B67r!#B65r!#B65r!#B65r!#B65r!#B65r!#B67r!#B67r!#B67r!#B67r!#B67r!#B68r!yl~!yl~!ylOv!yl>!w@-64!yl/w!yl064!yl;64!yl764!yl764!yl564!yl564!yl564!yl564!yl564!yl764!yl764!yl764!yl764!yl764!yl864!yl~!yl~!ylOx!yl>!vV/7!yl/y!yl17!yl<7!yl87!yl87!yl67!yl67!yl67!yl67!yl67!yl87!yl87!yl87!yl87!yl87!yl97!yl~!yl~!ylOz!yl4!yi&:!u~,4!#qe/{!#;E0!#qe;4!#qe74!#qe74!#qe54!#qe54!#qe54!#qe54!#qe54!#qe74!#qe74!#qe74!#qe74!#qe74!#qe84!#qe~!#qe~!#qeM|!yi3O2!s$C!$Jf54LO3S6}p!$z/$!sE3g00C7S6~O3S70!sJ<5n2S71!$Kt&7!$Fo4g02:iS73O3S74!wl,73Q73O2S75!{R073!${j'!s;1Y!{M473!$yh+!s<1M!{M273!$|0&!s:1R!{M273!${z&!s:1W!s:6X!{M473!${'+!s<1\!{M473!$zu+!s<1^!{M473!$zg,!s=1`!{Me!s4i!{My76!{M3!{&6YO3S7!#3H-Y!yo&8!#6C0Y!yo64Y!yo74Y!yo74Y!yo54Y!yo54Y!yo54Y!yo54Y!yo54Y!yo74Y!yo74Y!yo74Y!yo74Y!yo74Y!yo84Y!yo~!yo~!yoO9!yoFZO3S7!#=9-Z!yo&;!yo1Z!yo7Z!yo8Z!yo8Z!yo6Z!yo6Z!yo6Z!yo6Z!yo6Z!yo8Z!yo8Z!yo8Z!yo8Z!yo8Z!yo9Z!yo~!yo~!yoO<!yoFMO3S7=!v6-M!yo&>!yo1M!yo7M!yo8M!yo8M!yo6M!yo6M!yo6M!yo6M!yo6M!yo8M!yo8M!yo8M!yo8M!yo8M!yo9M!yo~!yo~!yoO?!yoFPO3S7@!v6-P!yo&A!yo1P!yo7P!yo8P!yo8P!yo6P!yo6P!yo6P!yo6P!yo6P!yo8P!yo8P!yo8P!yo8P!yo8P!yo9P!yo~!yo~!yoOB!yoFRO3S7C!v6-R!yo&D!yo1R!yo7R!yo8R!yo8R!yo6R!yo6R!yo6R!yo6R!yo6R!yo8R!yo8R!yo8R!yo8R!yo8R!yo9R!yo~!yo~!yoOE!yoFVO3S7F!v6-V!yo&G!yo1V!yo7V!yo8V!yo8V!yo6V!yo6V!yo6V!yo6V!yo6V!yo8V!yo8V!yo8V!yo8V!yo8V!yo9V!yo~!yo~!yoOH!yoFWO3S7I!v6-W!yo&J!yo1W!yo7W!yo8W!yo8W!yo6W!yo6W!yo6W!yo6W!yo6W!yo8W!yo8W!yo8W!yo8W!yo8W!yo9W!yo~!yo~!yoOK!yoFXO3S7L!v6-X!yo&M!yo1X!yo7X!yo8X!yo8X!yo6X!yo6X!yo6X!yo6X!yo6X!yo8X!yo8X!yo8X!yo8X!yo8X!yo9X!yo~!yo~!yoON!yoF[O3S7!x[/[!yo&P!yo1[!yo7[!yo8[!yo8[!yo6[!yo6[!yo6[!yo6[!yo6[!yo8[!yo8[!yo8[!yo8[!yo8[!yo9[!yo~!yo~!yoOQ!yoF\O3S7R!v6-\!yo&S!yo1\!yo7\!yo8\!yo8\!yo6\!yo6\!yo6\!yo6\!yo6\!yo8\!yo8\!yo8\!yo8\!yo8\!yo9\!yo~!yo~!yoOT!yoF]O3S7!x3/]!yo&V!yo1]!yo7]!yo8]!yo8]!yo6]!yo6]!yo6]!yo6]!yo6]!yo8]!yo8]!yo8]!yo8]!yo8]!yo9]!yo~!yo~!yoOW!yoF^O3S7X!v6-^!yo&Y!yo1^!yo7^!yo8^!yo8^!yo6^!yo6^!yo6^!yo6^!yo6^!yo8^!yo8^!yo8^!yo8^!yo8^!yo9^!yo~!yo~!yoOZ!yoF_O3S7!yX/_!yo&\!yo1_!yo7_!yo8_!yo8_!yo6_!yo6_!yo6_!yo6_!yo6_!yo8_!yo8_!yo8_!yo8_!yo8_!yo9_!yo~!yo~!yoO]!yo4!yl2`O3S7^!v3-`!yl&!%?%04`!yl7`!yl8`!yl8`!yl6`!yl6`!yl6`!yl6`!yl6`!yl8`!yl8`!yl8`!yl8`!yl8`!yl9`!yl~!yl~!ylO!%>13!$7$O6}Q4|Q!%x{D!%a25P!w-+f0!zf&!%?0/f0!ze5f0!zd6f0!zc6f0!zb4f0!za4f0!z`4f0!z_4f0!z^4f0!z]6f0!z\6f0!z[6f0!zZ6f0!zY6f0!zX7f0!zW~!zW~!zWO!%>t1i381kpB0138!&#>&7cO1S7d!#<P-70Q!s7'!$=Y-74g00@;S7eQ7c!z'$!s[07Q!s?%4Y!s?2:!s?'Z!s?2=!s?'M!s?2@!s?'P!s?2C!s?'R!s?2F!s?'V!s?2I!s?'W!s?2L!s?'X!s?2O!s?'[!s?2R!s?'\!s?2U!s?']!s?2X!s?'^!s?2[!s?'_!s?$!s<&^!s<'`O2!#3IGg0;njS7fQ5\fiQ5]O3ef3Q1@!#3Re!$KF+7g!#3W1!$KE8f0!$KD5f0!$KC5f0!$KB3f0!$KA3f0!$K@3f0!$K?3f0!$K>3f0!$K=5f0!$K<5f0!$K;5f0!$K:5f0!$K95f0!$K86f0!%Dd~!%Dd~!%DdK7!%701!#3W/!&+R%!%pc$hO6eQ1@Q7c!s=3S7ieQ7i!sD$!%tO&!s[-g0<0WS7jflfkQ4;!zp8fhfXfWQ1!'#=-!&h+2rQ10!s+'sQ10f4!&rA$!'F\&f!&hP&3O2O4!&hR`i!&RG$S@Q!&:F%!~4$1>Q1~O1S7k!&=|$!&:d$2!'FS&!|Z'O3O3S7lg02gj!&<]%!sH&ZO2S7m!st-!sV'!&=WN7lQ41Q7m!&;~'!&;|Fi394__x!%`R$9i3:4__x4!s4$:!w=1;Q1=Q1tf0Q7!}W$wf1f2O2O2Q1=f3!u+-!&1$&1tf1!sR+!'E'%f4!&mE/!&<N%pB1139!s+$:f0fmQ16fh!'46$Q18fhO1fcO5!&<Y$S7n!t-+g02M]S7o!#5bW4y!&3B'!&</'7pO!u%+Q4aQ7!'M^$7HS7q!s3$!u:$l!&<-$g0:biS7r!&8pC!&52&1!s`$f_O;g0<2JS7s!{]>_O6g0<4=S7t!|'Af_O8O^O@OB!&XO'TO2S7ug06fUS7vp,1uO1O6Q!%qD$OB!&9`6!&_C$1NfiQ1RO2S7w!&'3%!&-j&!&gq$!y0%5!s+$!&ge$!&_`9!&9K8I!&9KTI!&9K_I!&9K\!sa$S7xO!&9K@7x!&9K$!sO%!&9K%!s;%!&=m$!&9F7!&-6,!s/%!&9/&O1S7yO1S7z!s6,{!&922Q5;Q5<Q5?Q5@Q5Bg0<5og0<7]g0<9Kp,2Hh!&5,B=Q7{Q5DO2Q!&5s3!%l=%!sgB!&1x,!tz/|Q!&5<E7|fiQ!&4w1!&4/$QQ!&3K%<;9g0<<gg0<>U!uH&S!vg9hQ!vP%}!tT'fiQ!&32|Y!s_,4!&>6'!ur%~!s5/!s$AS80!&3<+80!&3<%!&2p$XQ1>Q7~O1S8!&3B'XQ8!&3=$g0<@Cg0<B1g0<C_!v8&!&2cQhQ!vK,S82O5S83!&2^~!&2^~!&2^y82!&2^&84!&2^,5^Q!&2@&Q5`Q83!&2;$Q!&26&!#\R$8!$y_+!&1j&85!#J9+!sJ'!&21,86!sE5!&21+87!sD5!tw&O3S88Q82O3S89!sL6ZO3S8:p,!&21$8;!sI6iO3S8<p,!&21$8=!tw6lO3S8>!&2%$8?!sj6jO3S8@!&2%$8A!sh6qO3S8B!&1y$8C!sh6kO3S8D!uf&E!v+6NO3S8F!sG&G!t16MO3S8Hp,!&1y$8I!sI6zO3S8Jp,!&1q$8K!sI6}O3S8Lp,!&1i$8M!tX6rO3S8Np,!&1i$8O!sI564O3S8Pp,!&1Y$8Q!sI6!t,$R!#Jx$O3S8S!t53!w;$T!#K'$O3S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2Q!&0c$86Q8d!&0c%87Q8cQ!&0X$89Q8b!{O&8!{H&8;Q8aQ!&/r$8=Q8`Q!&/4$8?Q8_Q!&-T$8AQ8^Q!&,t$8CQ8]Q!&,<$8EQ8\Q!&+a$8GQ8[Q!&+D$8IQ8ZQ!&'^$8KQ8YQ!&&x$8MQ8XQ!&&:$8OQ8WQ!&%T$8QQ8VQ!&$n$8SQ8UQ6\Q!&#DJ!};%!|z%!|b/8!#Ol'_Q82Q!%x+>8!$aV'a!sQ$!%qi=8<!sQ'c!sQ$!%kN=8>!sQ'e!sQ$!%e3=8!$UE'g!sQ$!%^p=8B!sQ'i!sQ$!%XU=8D!sQ'k!sQ$!%R:=8!$I4'm!sQ$!%Kw=8H!sQ'o!sQ$!%E\=8J!sQ'q!sQ$!%?A=8!$<{'s!sQ$!%8~=8N!sQ'u!sQ$!%2c=8!#Xi'w!sQ$!%+H=8!$0j'y!sQ$!$~,:8!#WW'{!sN$!$wje84Q4LO3S8ep!$wF684Q6~O3S8f!sE;!$w`+8g!sD63O3S8!&$O&75Q82Q!$qJC84Q4YO3S8i!s^'8!s^$9!s^FZO3S8!%zy&7;!s^$<!s^FMO3S8k!s^'>!s^$?!s^FPO3S8l!s^'A!s^$B!s^FRO3S8!%v'&7D!s^$E!s^FVO3S8n!s^'G!s^$H!s^FWO3S8!%pU&7J!s^$K!s^FXO3S8!#_m&7M!s^$N!s^F[O3S8q!s^'P!s^$Q!s^F\O3S8!%k_&7S!s^$T!s^F]O3S8s!s^'V!s^$W!s^F^O3S8!%f1&7Y!s^$Z!s^F_O3S8!#cO&7\!s^$!#xu?84!#xu$8!%`X&7_!s[$!#rd`8e!#rdc7a!tV$!#9n1!#l^08wO1S8x!v$/8fQ!s7'!~W/8hQ7eQ8w!#lY38i!s?&!#lY28j!s?'!#lY18k!s?'!#lY18l!s?'!#lY18m!s?'!#lY18n!s?'!#lY18o!s?'!#lY18p!s?'!#lY18q!s?'!#lY18r!s?'!#lY18s!s?'!#lY18t!s?'!#lY18u!s?'!#lY-8v!s<'!#lYJQ7fQ83!z;$!#lTh7g!yB$!#fIS8w!#fI38yeQ8y!sD%3!s[5!#fD&I!#fD>!#`H,Q!#`C`IO!#`C,8z!#`C0!s6%q!s-$O!#`>,Q!#`9GI!#`91Q7s!uM>_O6Q7t!unA!#`/,7uQ!#_vKIO1Q!#_lR!'>B%1!#ly$f^f[fQf1f0!#dk$34!s+$5i3;4TW6!s4%;!&s~7bO1Q1Nfa!&s~$`!tR0S8{eQ!s&-i3<2RE!t[$<!tU$ZpB!'MD~!'MDhi3=3HST!uz$=!s+$6i3>5H!'x>$213>!s+$1!sV$3!vC8@!vC%?!vC%>!wo1i3?3_H0!v5$?i3@2_H!s2$!'T7$4O4i3A3AI'!t4$Ai3B2Hw!s2$Bi3C2HP!sS$!'T@$!xW%!vz%!'}P&3D2cx!sV$Di3E2c!u`$3Ei3F2l!s2%Fi3G2!'z&$3G!s+$3i3H1R!s1$Hi3I4sit!yf%IQ11Q1=f1!#l4,1ei3J2I!u'%Ji3K1B!s1$Ko").
Qed.

Lemma pcall_nat : forall k : nat, PCALL (Z.of_nat k).
Proof.
  induction k as [|k IH].
  - intros site R M st lf cf cx AI MB. exfalso. pose proof (M2v_nonneg _ _ _ _ _ _ _ _ AI). cbn [Z.of_nat] in MB. lia_std.
  - rewrite Nat2Z.inj_succ. apply pcall_step. exact IH.
Qed.

Theorem pcall_all : forall B, PCALL B.
Proof.
  intros B site R M st lf cf cx AI MB.
  apply (pcall_nat (Z.to_nat (M2v st + 1)) site R M st lf cf AI). pose proof (M2v_nonneg _ _ _ _ _ _ _ _ AI). lia_std.
Qed.

End U2.
End FXG.
End S_U2C.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S Require Import SBase. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S Require S_Entry. Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S.S_Entry.S_Loop. Import S_Ret. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.I9S Require Import S_Entry. Import S_Uw. Import S_LeaveA. Import S_Leave. Import S_Inflate. Import S_U2A. Import S_U2B. Import S_U2C.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Lemma le_cell_range : forall k bs i, 0 < k <= 8 -> 0 <= le_cell k bs i < 2 ^ (8 * k).
Proof.
  intros k bs i Hk. unfold le_cell.
  pose proof (bytes_le_to_Z_nonneg (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs))) as H0.
  pose proof (bytes_le_to_Z_bound (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs))) as H1.
  pose proof (firstn_le_length (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)) as Hl.
  assert (2 ^ (8 * Z.of_nat (length (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)))) <= 2 ^ (8 * k)).
  { apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma mem_wr_arrk_exists : forall k M base n,
  0 < k <= 8 -> 0 <= n -> 0 <= base -> base + k * n <= two64 ->
  mem_wr R_segs M base (k * n) ->
  exists f, mem_arr k R_segs M base n f /\ (forall i, 0 <= f i < 2 ^ (8 * k)).
Proof.
  intros k M base n Hk Hn Hb Hbn W.
  destruct (mem_wr_readable R_segs wr_rd_R M base (k * n) W ltac:(lia)) as (bs & Hbs & Hlen).
  exists (le_cell k bs). split.
  - apply (mem_arr_of_bytes R_segs k M base n bs Hbs); lia.
  - intros i. apply le_cell_range. exact Hk.
Qed.

Section ZA.
Variables (u p q n gp tp s5 s6 s7 s8 s9 s10 s11 : Z) (fin : Z -> Z) (MD : Model) (T : TSet).
Variable zc : Z.   (* [comment removed for export] *)
Hypothesis Hh : m_halted MD = None.
Hypothesis Hfin : forall i, 0 <= i < n -> 0 <= fin i < 256.
Hypothesis Hu0 : zc + FRA <= u. Hypothesis Hzimg : DATA_LO + DATA_LEN <= zc. Hypothesis Hu1 : u + 208 <= 140737488355328. Hypothesis Hua : u mod 16 = 0.
Hypothesis Hp0 : 0 < p. Hypothesis Hp1 : p + STATE_SIZE <= zc. Hypothesis Hpa : p mod 16 = 0.
Hypothesis Hq1 : 1 <= q. Hypothesis Hn0 : 0 <= n. Hypothesis Hn1 : n < 67108864. Hypothesis Hqn : q + n <= zc.
Hypothesis Spq : ZSEP (p + STATE_SIZE <= q \/ q + n <= p).
Hypothesis Spob : ZSEP (p + STATE_SIZE <= BUF \/ BUF + 262144 <= p).
Hypothesis Sobq : ZSEP (BUF + 262144 <= q \/ q + n <= BUF).
Hypothesis Sprom : ZSEP (p + STATE_SIZE <= ROM_LO_ALL \/ ROMHI_S <= p).
Hypothesis Rgp : 0 <= gp < two64. Hypothesis Rtp : 0 <= tp < two64.
Hypothesis Rs5 : 0 <= s5 < two64. Hypothesis Rs6 : 0 <= s6 < two64. Hypothesis Rs7 : 0 <= s7 < two64. Hypothesis Rs8 : 0 <= s8 < two64.
Hypothesis Rs9 : 0 <= s9 < two64. Hypothesis Rs10 : 0 <= s10 < two64. Hypothesis Rs11 : 0 <= s11 < two64.
Hypothesis MEMCPY : memcpy_spec_s.
Hypothesis ADLER : adler32_spec_s.
Hypothesis A_HEAD : arm_stmt L_HEAD HEAD.
Hypothesis A_DICTID : arm_stmt L_DICTID DICTID.
Hypothesis A_DICT : arm_stmt L_DICT DICT.
Hypothesis A_TYPE : arm_stmt L_TYPE TYPE.
Hypothesis A_TYPEDO : arm_stmt L_TYPEDO TYPEDO.
Hypothesis A_STORED : arm_stmt L_STORED STORED.
Hypothesis A_COPY_ : arm_stmt L_COPY_ COPY_.
Hypothesis A_COPY : arm_stmt L_COPY COPY.
Hypothesis A_TABLE : arm_stmt L_TABLE TABLE.
Hypothesis A_LENLENS : arm_stmt L_LENLENS LENLENS.
Hypothesis A_CODELENS : arm_stmt L_CODELENS CODELENS.
Hypothesis A_LEN_ : arm_stmt L_LEN_ LEN_.
Hypothesis A_LEN : arm_stmt L_LEN LEN.
Hypothesis A_LENEXT : arm_stmt L_LENEXT LENEXT.
Hypothesis A_DIST : arm_stmt L_DIST DIST.
Hypothesis A_DISTEXT : arm_stmt L_DISTEXT DISTEXT.
Hypothesis A_MATCH : arm_stmt L_MATCH MATCH.
Hypothesis A_LIT : arm_stmt L_LIT LIT.
Hypothesis A_CHECK : arm_stmt_ob L_CHECK CHECK.
Hypothesis A_LENGTH : arm_stmt L_LENGTH LENGTH.

(* [comment removed for export] *)
Definition st_init (vlen vofs vext vlb vdb vnc vnl vnd vsh : Z) : ist :=
  IST HEAD 0 (-1) 0 0 0 0 262144 0 vlen vofs vext (CDyn 0) (CDyn 0) vlb vdb vnc vnl vnd vsh 0 0 0.

Lemma ainv_init : forall (lf cf : Z -> Z) vlen vofs vext vlb vdb vnc vnl vnd vsh W0 ra,
  (forall i, 0 <= i < N_LENS -> 0 <= lf i < 65536) -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) ->
  0 <= vlen < 4294967296 -> 0 <= vofs < 4294967296 -> 0 <= vext < 4294967296 -> 0 <= vlb < 4294967296 -> 0 <= vdb < 4294967296 ->
  0 <= vnc < 4294967296 -> 0 <= vnl < 4294967296 -> 0 <= vnd < 4294967296 -> 0 <= vsh < 4294967296 ->
  ainv (cxc u p q n gp tp s5 s6 s7 s8 s9 s10 s11 zc 0 0 0 W0 ra) (st_init vlen vofs vext vlb vdb vnc vnl vnd vsh) lf cf.
Proof.
  intros lf cf vlen vofs vext vlb vdb vnc vnl vnd vsh W0 ra Hlf Hcf R1 R2 R3 R4 R5 R6 R7 R8 R9.
  pose proof two64_eq as TW64.
  unfold ainv, RNG, WIN, MODE, st_init, cxc; icx_cbn. cbv [N_CODES N_LENS WIN_SIZE]. cbv [N_CODES N_LENS] in Hlf, Hcf.
  split; [| split].
  - split_conj; first [assumption | lia_std | change (2 ^ 0) with 1; lia_std].
  - split; [intros _; split; reflexivity | intros C; exfalso; exact (C eq_refl)].
  - split_conj.
    + left. reflexivity.
    + intros _. split; [left; reflexivity | reflexivity].
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros E. exfalso. revert E. unfold codes_liveP. cbv [LEN_ LIT HEAD]. lia_std.
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros E. exfalso. revert E. cbv. discriminate.
    + intros [E|E]; exfalso; revert E; cbv; discriminate.
Qed.

Theorem za_cps : forall Rb l M,
  zget_l Rb l kSP = u + -32 -> zget_l Rb l kS1 = u -> zget_l Rb l kA0 = p ->
  zget_l Rb l kS3 = n -> zget_l Rb l kS4 = 262144 -> zget_l Rb l kS5 = s5 ->
  zget_l Rb l kGP = gp -> zget_l Rb l kTP = tp ->
  zget_l Rb l kS6 = s6 -> zget_l Rb l kS7 = s7 -> zget_l Rb l kS8 = s8 -> zget_l Rb l kS9 = s9 ->
  zget_l Rb l kS10 = s10 -> zget_l Rb l kS11 = s11 ->
  rom_ok M -> mem_wr R_segs M (u + -1024) 1232 -> mem_wr R_segs M p STATE_SIZE ->
  mem_arr 1 R_segs M q n fin ->
  mem_u64 R_segs M (u + -32) BUF -> mem_u64 R_segs M (u + -24) (u + 160) -> mem_u64 R_segs M (u + -16) (u + 168) ->
  mem_u64 R_segs M (u + -8) RA_II ->
  mem_u64 R_segs M (u) q -> mem_u32 R_segs M (u + 8) 0 ->
  mem_u64 R_segs M (u + 64) A_ZCALLOC -> mem_u64 R_segs M (u + 72) A_ZCFREE -> mem_u64 R_segs M (u + 80) 0 ->
  KZE2 u p gp tp s5 s6 s7 s8 s9 s10 s11 MD T M 0 ->
  KZW u p q n gp tp s5 s6 s7 s8 s9 s10 s11 fin MD T M zc 0 ->
  realizes R_segs (zcfg R_segs L_ZA (zupd Rb l) M MD) T.
Proof.
  intros Rb l M Lsp Ls1 La0 Ls3 Ls4 Ls5 Lgp Ltp Ls6 Ls7 Ls8 Ls9 Ls10 Ls11
         ROM Wstk Wp Hin Fm32 Fm24 Fm16 Fm8 S8 S16 S72 S80 S88 HZE2 HZW.
  pose proof two64_eq as TW64.
  assert (Hwph : wok p q n zc 0).
  { unfold wok, ZSEP. cbv [WIN_SIZE ]. pose proof Hzimg as Hz'. cbv [DATA_LO DATA_LEN] in Hz'. split_conj; try lia_std; try (left; reflexivity). reflexivity. }
  eapply (za_prefix_s Rb l M MD T u p q n zc gp tp s5 s6 s7 s8 s9 s10 s11 fin Hh); try eassumption.
  intros R' M' vlen vofs vext vlb vdb vnc vnl vnd vsh.
  intros Gsp Gs0 Gs1 Gs2 Gs3 Gs4 Gs5 Ggp Gtp Gs6 Gs7 Gs8 Gs9 Gs10 Gs11
         ROM' Wstk' Wp' Hin' T8 T16 T32 T40 T64 T72 T80 T88
         P0 P8 P12 P16 P24 P48 P56 P60 P64 P68 P72 P80 P88 P92 P96 P100 P104 P112 P120 P124 P128 P132 P136 P140 P144 P7144
         Rlen Rofs Rext Rlb Rdb Rnc Rnl Rnd Rsh HP.
  zkeys. unfold ZSEP in *. cbv [STATE_SIZE FRA ROM_LO_ALL BUF A_ZCALLOC A_ZCFREE HEAD] in *.
  (* [comment removed for export] *)
  destruct (mem_wr_arrk_exists 2 M' (p + 168) 320 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mem_wr_sub; [exact Wp' | lia | lia])) as (lf & Hlens & Hlf).
  destruct (mem_wr_arrk_exists 4 M' (p + 1384) 1444 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mem_wr_sub; [exact Wp' | lia | lia])) as (cf & Hcodes & Hcf).
  change (2 ^ (8 * 2)) with 65536 in Hlf. change (2 ^ (8 * 4)) with 4294967296 in Hcf.
  pose proof (ainv_init lf cf vlen vofs vext vlb vdb vnc vnl vnd vsh (8 * (n - 0) + 0 + (262144 - 0)) RA_C2
                ltac:(intros i _; apply Hlf) ltac:(intros i _; apply Hcf) Rlen Rofs Rext Rlb Rdb Rnc Rnl Rnd Rsh) as AI.
  assert (HZE1 : KZE1 u p gp tp s5 s6 s7 s8 s9 s10 s11 MD T M 0) by (intros R1 M1; intros; exfalso; lia_std).
  eapply (pcall_all u p q n gp tp s5 s6 s7 s8 s9 s10 s11 fin MD T M zc Hh Hfin Hu0 Hzimg Hu1 Hua Hp0 Hp1 Hpa Hq1 Hn0 Hn1 Hqn
            Spq Spob Sobq Sprom Rgp Rtp Rs5 Rs6 Rs7 Rs8 Rs9 Rs10 Rs11 MEMCPY ADLER
            A_HEAD A_DICTID A_DICT A_TYPE A_TYPEDO A_STORED A_COPY_ A_COPY A_TABLE A_LENLENS A_CODELENS
            A_LEN_ A_LEN A_LENEXT A_DIST A_DISTEXT A_MATCH A_LIT A_CHECK A_LENGTH 0 Hwph HZE2 HZE1 HZW
            (M2v n (st_init vlen vofs vext vlb vdb vnc vnl vnd vsh) + 1) false R' M' (st_init vlen vofs vext vlb vdb vnc vnl vnd vsh) lf cf).
  - exact AI.
  - lia.
  - unfold u2regs. zkeys. split_conj; assumption.
  - unfold e_mem, cxc, st_init, i_cst, i_hooks, st_at, st_rest, strm_at, cp_addr, wsz; icx_cbn. cbv [STATE_SIZE o_codes BUF A_ZCALLOC A_ZCFREE N_LENS N_CODES].
    cbn [Z.eqb].
    split_conj; try assumption;
      first [ apply buf_writable
            | intros i Hi; exfalso; lia_std
            | match goal with H : mem_u64 R_segs ?My ?a ?v |- mem_u64 R_segs ?My ?a ?v' => replace v' with v by lia_std; exact H
                            | H : mem_u32 R_segs ?My ?a ?v |- mem_u32 R_segs ?My ?a ?v' => replace v' with v by lia_std; exact H end
            | match goal with |- ?G => idtac "EMSIDE" G end ].
  - eapply (framed_mpostL_trans _ _ _ _ _ _ (mpostL_refl R_segs M (fp_u2 u p 0)) HP).
    intros x Hx; eapply ranges_within_outside; [| exact Hx]; unfold fp_u2; cbv [STATE_SIZE WIN_SIZE]; cbn [Z.eqb]; ranges_within_tac.
Qed.
End ZA.
End FXG.
