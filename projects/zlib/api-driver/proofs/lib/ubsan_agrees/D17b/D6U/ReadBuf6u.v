(*         (Part D, unit E, E3,           ; SHARED-SITES row "read_buf contract (standalone)"): read_buf(strm, buf, size)
   on the dsl image (D6U, set 15) as a DI-level call kit for any frame with FR + 176 <= K (read_buf's 48 bytes and
   adler32's 128 below them), the FlushPend6u pattern. Blocks: [rb_a] (entry: the frame, len = min(avail_in, size),
   avail_in -= len, on to memcpy or to +0xd0 when len = 0), [rb_b] (+0x60: wrap 1 -> adler32, wrap not in {1, 2} ->
   +0xac), [rb_c] (+0x94: strm->adler := adler32's value), [rb_d] (+0xac: next_in += len, total_in += len), [rb_e]
   (+0xd0: the epilogue, a0 = len).
           (E14c,           ): and wrap 2. [rb_b] also takes `beq wrap, 2` (+0x78) to crc32 (+0x98: a0 := strm->adler,
   a1 := buf, a2 := len, ra := +0xa8), [rb_crc] is that call (Crc6u.crc32_run6u_rl from the DKH's rom_local6u,       
     ; crc32_z's 112 bytes below read_buf's 48), [rb_c2] the store at +0xa8 (strm->adler := crc32's value). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl AdlerModel DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  DeflBlkApi6u DeflKit6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflSlow6u_8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Crc6u.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ReadBuf6u () := KReplay.lz_vm "#%6XC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6U9DeflKit6u2DI!ua25Logic2eq00C8!uYVPropExec4getrK!w0D!xE>1Z!x>/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ8DSLayout6p_strmC56Stdlib6ZArith6BinInt1Z3sub!wK83and00!s^<2le!v[@1!s`>t!t\=powC!{Bs;cs_avail_in!t't7ds!w#%!t#s:cs_next_in!vM=addC;!}B_ReadBuf6u3FXG4rb_!v@h6ZIface7arr_le!w;u8cs_input!|+Z7BitsLib2BR!#4y_6Segs6u8s6u_segs!#5njFd!xa=mul!vnt>ds_lit_bufsize!u=kRZ!txt9ds_wind!#3,u7ds_prev!t#xhead!v'y_!wx[!t%@<ds_hash!t+$!#=;9x00I!#=;U6CatSim6msteps!#>#bmkst!}zg7s6u_rom!#BZ;4bool!#;W=3eqb!#5?tset!#9Ux=cset!#;]+<!~P_!#9;0Walk3RBS!szs6RBREGSC!#@;7no!#8ZZ8Z!#A`%5zp_in!slZ9!#C;$Tac6reg_inK!y^<list!#E23!sF31K!zFA2!#;@a6BR_o!#<-[!#E4';dsl_scalars!src:dsl_arrays!{Tg9TreeM!s0$tree_len!tqd9dsl_pendA!spZ6MemRel9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!v<$ing_bufK!#Q}B2!uta5cell!xBd8p!#?7%!t}<3na!}g?!sE$1!#G]rget!#Oaeprev!smfhead!#6]b;z!#31d!sr'9zsl!#Iw%!#>9^<DeflBlkApi6u:zsl_outA6u!#F~i6RZmisc!stj3CST!udm5rod!u_l3GDo!{fn3arr!#BE;6of_natC!#3b;length!#Afs:cs_out_!#J?v<!#WG'out!#@n76eq_ind!wvj<region_fact!}Bd6zp!u,$!tii8!#:p$_iC4!xo&9micromega;ZifyClasses;rew_iff!wV$!vP2Peano2lt!siB5mkrelI!#7}?!#Ie34Znat5Nat2Z6inj_lt!#a[72eq!#^@4!sb-9is_nonneg!{O<>pow_po!sN'!#NB7!#bj$!#KZ<:pow!sf+!v'4:ZM!v6,!s_$!w~$!#hN=!#Er$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#K5A1!sxA=!sx0C!xo<4find!#7a;3fs!#5T,5Lists7ListDef3nth!x;=prod00!#4xV3D6S@!#;_,_free3ZRFK!t;A1!u<=snd!#m3@;bv_unsigned!#=hl6zrh_S8!#<#<modulo!t?s1!swm9zrh_strm!szw8!szm7zrh_PB!ttn5zrh_O!svr!#vZ9or!#wfk5dsh_K!#?#b<zsl!#\w+!#Ox_4cell!#Kog!#q0B7add_0_r!#3z_Slow6_1_free5wf_ao!#d:_9u64_rang!#l/j8apart_ij!#7x59SatDivModCZ_mod!#?M%!#@d&!wJY:FillWinMem5!tJ$!#7yk:zr_!#Ft$s!xB<8ltb_spec!#9_;8BoolSpec!#g->ltb!#AW?3!sD@2!#AWE8!#?RD2!#?RH1!#K478!#K4$_!#ND<8eq!vIB7reflect00K!#=i96Forall02I!~RZ!#eI$8sidecon!#>?Y!so/c_de!#go\!#g%+3mkE!#>^<app!t0d6NoVa!#^:[!sn,2F0!udeF0'K!x1j1K!$7=?5Instr;branch_!sX&!#3qY!$04+4e!|@%!soj!u:U!tIl;!wNk3!soa6!#6i$!$5vA3!t|k5!w8T5!w8k<!#7UE7!#Bg75False!#4c[!$84-edK!#N]?!#U4/!#8hD5Psatz06!sOK2!tLN1!vNF6!#:}D3!sIE4!#;HH3!t_F5!sJF3!#F8`<cell_read_a!$:}<9mod_small!#]rA9and_morph!sOB6eq_iff!#>E8!#_F$f!t;C6mkapp2!sLB3in!#Dv68ZifyInst7Inj_Z_Z!#`DDapp!xmE7!#Gq_3rdn!#tmC1!$Jb:?!s<26BvBase=bytes_le_to_Z!~Ve6szwrap!soe<!so%!yp%!vyE6!#Fz<opp!#CuB1!#C+`9scs!#C,i=!t`%_of_rev!#fF73and!u$\!t8,7pins_okI!#9li0!#7AJ4!x<>3Po!wT]!#9u-vv!v?d8vb_go!#FPf8f!spk7rg!sp$I!#AAg!#Kca7flat_ok!sla6sok_ok!#4fJ>Riscv!sE+8store_ok!#bB<to_na!}Pe>symex_!t>'!#Av2!#r?%e!#qUEe!#9EA7!#sN%!z6e!yD&!z6e;!us&oun!$N[n3rbC!#H?`9sym!$Z~%!#N4k3!|lbsentry00K!smh1I!v?k!~Mb3ru!$?0d;!uK$!t_%!$_v=N00!#nn@5bv_eq!#4naregs!#4ne_reg!#8%echang!$;?[!so-sr_pi!$>W[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#B~_!v2+_log!#I;V7CatExec6wbytes!#HsRZ_to_le_!sc%!#jgh;DI_st_frame!uI_D!$4K$_!tr0!$,W9x!#H8\!#QI$@cell_write_other!#tNlB!t%-same_at!#hW;tra!|nc6s!$AF$3!#5<$7tactics<f_equal_help!tN89False_in!#30d:!$O=$_sub!ykj:!yk%strm!tlZ!#uI'@zsl_upd!#w,b!sw+8z!$J0&!ubi7DI_eqst!$tfs5cstrm!#_l\!#t_+!#SK%32_u64!#AUj4!tfW!#yV12_free=!#35&_sx32!$?is7ds_wrap!t#t8cs_adler!$[Usrbb!#;4\!$Ji0state!sph!ua%!|C_4DS6u9ds6u!wWy>ds!$TS-!z_f!$%7$6wf_lbs!ureB!ur$!$P8%!sH%!vok!$X2]!#<C%:in_franges!#g{E!$X/a<disj!t='!#=Td!wt$u_8B!$_K$!sJ%_out6u!tva?cell!sv-!#baD5!t?b!t9+!#?E`!#A_%!st,weak!$zNX!$5u6in_Fd!#`yJ5!sOK7!$2<jRZ!|lf!$X=,in_GDo".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* stops: memcpy, adler32, crc32, the returns from memcpy (+0x60) and adler32 (+0x94), the shared tail (+0xac), the
   epilogue (+0xd0) and the UBSan trap (+0xf0) *)
Definition rbC : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [AddrU.f_memcpy; AddrU.f_adler32; AddrU.f_crc32; (addr! (AddrU.f_read_buf + 0x60)); (addr! (AddrU.f_read_buf + 0x94));
       (addr! (AddrU.f_read_buf + 0xac)); (addr! (AddrU.f_read_buf + 0xd0)); (addr! (AddrU.f_read_buf + 0xf0))] [].

(* the bytes read_buf moves: len = min(avail_in, size) *)
Definition rb_n (X : deflate_state) (size : Z) : Z :=
  if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X).

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK176 : FR + 176 <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp K FR).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp K FR).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac u64c :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia
                    | u64c ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Definition rVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (rVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs rbC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in let Zi := fresh "Zi" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & Zi & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UI := fresh "UI" in let HKF := fresh "HKF" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Local Ltac di_frames HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_frames HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
          let H2 := fresh "HDI" in
          pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.DeflBlkApi6u.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* ------------------------------------------------------------------ *)
(* read_buf's saved registers and its register invariant              *)
(* ------------------------------------------------------------------ *)

Definition RBS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + -32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + -40) 8 (bv_unsigned (getr regs0 19)).

(* s0 = strm, s1 = len, s3 = buf, sp = SP - 48 *)
Definition RBREGS (R : bvmap 5 word) (buf len : Z) : Prop :=
  getr R 8 = zw strm /\ getr R 9 = zw len /\ getr R 19 = zw buf /\ getr R 2 = zw (SP - 48).

Definition RBPINS (buf len : Z) : list (Z * expr) :=
  [(8, EVar 34%nat); (9, ELit len); (19, ELit buf); (2, EAdd (EVar 33%nat) (ELit (-48)))].

(* ------------------------------------------------------------------ *)
(* entry: the frame, len, avail_in -= len, memcpy(buf, next_in, len) ret +0x60 (or +0xd0 when len = 0) *)
(* ------------------------------------------------------------------ *)

Lemma rb_a : forall regs m1 m X buf size,
  DI m1 m X -> getr regs 10 = zw strm -> getr regs 11 = zw buf -> getr regs 12 = zw size -> getr regs 2 = zw SP ->
  0 <= buf < 2 ^ 63 -> 0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
           (mkst R (if rb_n X size =? 0 then ((waddr! (AddrU.f_read_buf + 0xd0)) : word) else ((waddr! AddrU.f_memcpy) : word)) M s6u_rom)
    /\ DI m1 M (if rb_n X size =? 0 then X else set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - rb_n X size)))
    /\ RBS M regs /\ RBREGS R buf (rb_n X size)
    /\ (rb_n X size <> 0 ->
        getr R 18 = zw (rb_n X size) /\ getr R 10 = zw buf /\ getr R 11 = zw (INP + cs_next_in (ds_strm X))
        /\ getr R 12 = zw (rb_n X size) /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x60)) : word))
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 18; 19]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ReadBuf6u ()) [] "#?pzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005OS1DQ1Dg005mS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf4f3f2O<g0077S1F!tQ%7QS1Gf6g008SS1HQ!u[$96S1I!uI$!un$JO1S1Kg009TS1Lg00:0S1MQ15Q1KO2dO3O2g00:SS1Ng00;XS1Op,1p!uF%PO3Q!t;$Q1Gf7Q!t1$Q1IQ11!t+&QO1S1RQ1LQ!sz&R!sz&Q1Nf3O1!sf/8!sf-!w:%1!w=+SO1S1TO1S1U!ss-U!ss=9!ss1!sm&V!sc-V!sc,g00<_S1W!vr&2FRO2S1XO1S1YO3g00=<S1Zg00=WS1[g00>3S1\f6O2S1]g00>QS1^!w-$>mS1_Q1V!u{'!s%/!tR&`!s,%aO1S1bO1S1cO2S1dO2O2Q1ZQ1]Q1^f6Q!sm,!sP$eO2S1f!sK+[Q1\g00?JS1gg00@gS1hf9!t$%iO2Q1^Q1i!sj-!zf$jO2S1k!sj%!sg&B@S1lQ1hf:O1O1!s?$g00C\S1mQ!s?%;O1O1g00D9S1nf;f9O2!y$$EIS1o!zl%F\S1p!sR+O2O2f9Q!z~R>f=f<O<Q!w,$H6S1qg00I8S1r!x~-!y++!}U51!s/-!yC$s!tZ$!s$+S1tO1S1u!s<3v!t,71Q!sO5w!tV:1Q1t!sR1O1S1xg00JE!ul>O6S1y!v:1g00KOS1zg00KlS1{!sW$O1!tF$7O1S1|O2S1}f>f=O;!vG%MLS1~!w-P?f>g00NVS20f=!xG$P1S21!s2&QJS22f=O1Q1hf=O1O?!z+$F!xV%RcS23!sD$23!tk&O3!sG/T>S24!sG%4!sG-FQ1DQ1{!s~%!uM'O3O2!ya&U\S25Q1>Q1>Q25Q1B!s%$Zg00V6S26Q1rg00W:S27p,2fxfC!~:$<!wW11!s+=!{B%1S28!wo3!s=%9Q1LO3S2:fAg00X<S2;O5Q!t<'1g00YHS2<!#6R$YhS2=Q1nf@f>O2S2>Q1\O2S2?!tc:!s%+!s5$!tQ%S2@!tT5A!tT&B!so41!s%4!s>/!s/%T!uO5!t,1C!t,&Dn010!s#$20000f0Q2;O5!x6&!}jQBf0Q2<Q1CQ2?f@g00ZES2E!s0$[_S2FQ1hf@O1Q1WQ1g!s3&O1Q2>!xh%!tW1!~Z']>S2Gf0fCO2!s7%^RS2Hf1f?Q2>!tu$g00_iS2I!yo&!wH%3O1!zH'=Q1Gf2!#8N01!|Q%2J!v'%K!v'&LO2S2MQ1NQ1nfAf?O2O1S2N!{<,!sr1!s]'OO2S2PQ1N!uH$!sS:R!sS&QO2S2R!t2$mg00`BS2S!vq$O1!#6a%A!wj$2!sq=U!sq&TO2S2UQ!to%!u`7!u|$!sQ$VO2!|4=!s%$!zB7W!sd&XO3S2Y!wm%O2!#@>$Q16Q15O1S2!tq$2<g00aHS2[f0g00bPS2\Q2ZQ2VQ!s/%!td&V!sy&]!s=1IQ18O1S2^!sE&_!sE32JO1S2`!sE&a!sE&2O!s/'Q!s/'T!s/'L!t041Q!x_'b!sn&cg00c0S2dQ2ZO1O3S2eO3S2fO3!s$/S2gO2g00cPS2hO3S2i!w5,3f1O2S2jQ1GfEf1O2O3!v>%i201rpB1120!vW'O2i211MpB0121O2i221R!s3$2O2f0Q1qQ1rQ1vQ1wQ1xQ!#8^2Q1}f@f?O;!y'$!#85PBfAQ20!}4$21!s,%2!}B%!}<%!#7~+Q23!sF%!#7y5Q24!sB%!#7t6@!#7t6!tyVCfBQ20fA!ty%!s,$2!s,$!|$&!ty1A!ty>A!ty;A!ty5Q!#9h6Q26Q1r!#8H'GQ2:fEQ!#8\0Q2<Q1=Q!#8R$DfBO2S2k!#8R%lQ2BQ!#6`nF!#6`+lfDQ2EfDQ!#6V$D!#6V-D!#6V$k!#6V;Q2Gf0fG!wf%2Hf1fCQ2k!ta%!#6G+k!#6G3!#5r'EfC!#5r$m!#4R-!#5Z$D!#4g0!#5B&Q!#5=2E!#5=62UQ!sz$!#3t32ZQ!},+!||%I!}0%n!}#'!|z3!|u'!|p/!zIQ!v}$0fC!zI%!s,$2!s,$1hfC!zI4D!zI>D!zI;D!zI6!s{/E!s{>E!s{;E!s{3!{DGKQ2:fI!{D?HfFO2S2o!{D&p!{DsJ!{D,pfHQ2EfH!{D&H!{D/H!{D%o!{DBK!{D-GQ2o!{D3o!{D=IfG!{D%q!{D5H!{DJI!{D;q!{DIM!#9B-!{AG!yH'G!yH>H!yH;H!yH4!s]/I!s];I!s]1!y}GOQ2:fM!y}?LfJO2S2r!y}&s!y}sN!y},sfLQ2EfL!y}&L!y}/L!y}%r!y}BO!y}-KQ2r!y}3r!y}=MfK!y}%t!y}5L!y}JM!y};t!y}IQ!y}Y4fK!y&;L!y&1g00d0!#@fCNfMf=!#Ii&e6S2u!sY/fN!sR'fMO8!sK%fBS2vQ1r!sB%fMO4!s>%gMS2wfM!w7$g00heS2x!sM'p!sM,ioS2y!tY+f!#IY$g00k7S2z!sz%g00l<S2{!x@&zfNg00mES2|!#^/$Q1}O3!vh$!x[%A!sr&0O1g00nSS2}Q1@O1S2~O3O1S30!sP+fPf!ys$!s?$!#D]&31x!wG$3!wG,O!#8]%!v,2O!v,+N!v,$Q!v$%!s=$fN!uY$Q2wfN!z4%!uv%O!sV&!sC%!uq-O!uV+!sf$Q!ug-OQ!ub4!u;/Q!u;4!u65!~qGTQ2:fR!~q?QfOO2S31!~q%32!~qsS!~q+32fQQ2EfQ!~q&Q!~q/Q!~q$31O!~qAT!~q-PQ31!~q2!u=%!~q9RfP!~q$33!~q5Q!~qJR!~q:!sz$!~qFV!~qR!z[2Q!z[+P!z[/R!z[$Q!z[+Q!z[/R!sV$Q!z[5R!zJ+R!z[3R!z[AT!z[G!tl+S!tl$R!tl+R!tl/!uD%R!tl5S!t[+S!tl3S!tlAU!tlD!|GGXQ2:fV!|G?UfSO2S34!|G&5!|GsW!|G,5fUQ2EfU!|G&U!|G/U!|G%4O!|GAX!|G-TQ34!|G34!|G=VfT!|G%6!|G5U!|GJV!|G;6!|GIZ!|GS!z9$U!z9$T!z9+U!z9/V!z9$U!z95V!z$+V!z93V!z9AX!z9E!tW%V!tW/W!tW$V!tW5W!tF+W!tW3W!tWAY!tWB!{hG\Q2:fZ!{h?YfWO2S37!{h&8!{hs[!{h,8fYQ2EfY!{h&Y!{h/Y!{h%7!{hB\!{h-XQ37!{h37!{h=ZfX!{h%9!{h5Y!{hJZ!{h;9!{hI^!{hSwfX!y|/Z!y|$Y!y|5Z!yk+Z!y|3Z!y|A\!y|C!tK+[!tK$Z!tK5[!t:+[!tK3[!tKA]!tK@!{GG`Q2:f^!{G?]f[O2S3:!{G&;!{Gs_!{G,;f]Q2Ef]!{G&]!{G/]!{G%:!{GB`!{G-\Q3:!{G3:!{G=^f\!{G%<!{G5]!{GJ^!{G;<!{GIb!{GS!yp$]!yp$\!yp5^!y_+^!yp3^!ypA`!ypA!t62_!s}+_!t63_!t6Aa!t6>!z~GdQ2:fb!z~?af_O2S3=!z~&>!z~sc!z~,>faQ2Efa!z~&a!z~/a!z~%=!z~Bd!z~-`Q3=!z~3=!z~=bf`!z~%?!z~5a!z~Jb!z~;?!z~If!z~S!y[-a!yJ+b!y[3b!y[Ad!y[?!sh%c!sy3c!syAe!sy<!zTGhQ2:ff!zT?efcO2S3@!zT&A!zTsg!zT,AfeQ2Efe!zT&e!zT/e!zT%@!zTBh!zT-dQ3@!zT3@!zT=ffd!zT%B!zT5e!zTJf!zT;B!zTIj!zTSzfe!yF3f!yFAh!yF=!sf%g!sfAi!sf:!z+GlQ2:fj!z+?ifgO2S3C!z+&D!z+sk!z+,DfiQ2Efi!z+&i!z+/i!z+%C!z+Bl!z+-hQ3C!z+3C!z+=jfh!z+%E!z+5i!z+Jj!z+;E!z+In!z+Ui!y3Al!y3:fV!#sxRlfkQ20fjO1Q21!s,%2!s,$!un&?!#c+$o5S3FQ1rflg0109S3G!tl'!$'{$g011BS3Hg011aS3IO1Q1oQ1DQ20fkO1O2g012@S3J!s:/O7Q1ZQ!s~,3SS3K!s~'VQ3H!s%$IO1O1S3L!sw'1!sc%Q!sr&1!sr94ZS3M!sr-!se+2!se12!se-g015aS3N!sj$Q!$DU&!vY&1SQ1h!sS$6!sQ%6mS3O!sQ$!sH$!sD'!#fm$187S3P!sA23!sA%9LS3Q!wkPmfl!sj'<g01:ZS3R!sN$!vi&!u|&!uD&!sQ'5!y{,!#:CHqQ2:fo!#3=>nflO2S3S!#3=%T!#3=rp!#3=+TfnQ2Efn!#3=%n!#3=-n!#3=$S!#3=Aq!#3=,mQ3S!#3=2S!#3=<ofm!#3=$U!#3=4n!#3=Io!#3=:U!#3=Hs!#3=Q!{c%nQ!}R3!|T'!}H,m!{h/!s5&!|O/oQ!}>0!}1-n!}11n!s`6!}+:!s`02!s`0!}#$o!}#9n!}#&Q!|z%o!|_+n!|z&Q3P!s<2!w4$!|pRpfo!se'<Q!|k-n!|k%!s,$!u'$!sL'!|k1!uv+p!vX<o!vX1o!vX3p!vX<!s`02!s`0!vX$p!vX9o!vX1p!vB+o!vX-!s<1!vXWqf!se+!vX0o!vX%!s,$!u'$!sL'!vX-!#4CFuQ2:fs!#4C>rfpO2S3V!#4C%W!#4Crt!#4C+WfrQ2Efr!#4C%r!#4C-r!#4C$VO!#4C@u!#4C,qQ3V!#4C2V!#4C<sfq!#4C$X!#4C4r!#4CIs!#4C:X!#4CHw!#4CWr!{}<q!{}1q!{}3s!{}<r!{}1r!{}3s!{}9r!{}1s!{g+r!{}-!s<1!{}Wtfs!se'!{}0r!{}%!s,$!u'$!sL'!{}/!ut+t!ut<s!ut1s!ut3t!ut9s!ut1t!u^+s!ut-!s<1!utWuft!se'!ut0s!ut%!s,$!u'$!sL'5!~qOyQ2:fw!~q?vftO2S3Y!~q&Z!~qsx!~q,ZfvQ2Efv!~q&v!~q/v!~q%Y!~qBy!~q-uQ3Y!~q3Y!~q=wfu!~q%[!~q5v!~qJw!~q;[!~qI{!~qXv!{A<u!{A1u!{A3w!{A9v!{A1w!{'+v!{A-!s<1!{AWxfw!se'!{A0v!{A%!s,$2!xu%!sL%5!~50!u8$x!u89w!u81x!tz+w!u8-!s<1!u8Wyfx!se'!u80w!u8%!s,$2!s,$!sL&5!}QM}Q2:f{!}Q?zfxO2S3\!}Q&]!}Qs|!}Q,]fzQ2Efz!}Q&z!}Q/z!}Q%\!}QB}!}Q-yQ3\!}Q3\!}Q={fy!}Q%^!}Q5z!}QJ{!}Q;^!}QHp+01@!}TS!z`$z!z`9y!z`1{!zJ+z!z`-!s<1!z`W|f{!se'!z`0z!z`%!s,$2!x>%!sL%5!|p-!th$|!tR+{!th-!s<1!thW}f|!se'!th0{!th%!s,$2!s,$!sL&5!|HJp+01BQ2:!wy$!|N?~f|O2S3_!|N&`!|Nrp+01A!|Q,`f~Q2Ef~!|Q&~!|Q/~!|Q%_!|QA!uO$!|T-}Q3_!|T3_!|T<!{$%}!|W%a!|W5~!|WI!sm$!|Z;a!|ZLD!|ZS!zJ$~!z4+}!zJ,!t`$!s?+~!zMY!ws$!yH%!sk&!zS0~!zS%!s,$2!x&%!sL%5!|;+!tV$A!tV'!vE'!tYZB!ss$!sn-!t\/!s:&Q21!s0+2!s0'!sX,5!|;LF!|;&D!|;>p+01C!tc$O2S3b!|A&c!|AvE!|A,c!tD$Q2E!s-&F!uU&C!|J-!s6&O1Q3b!|MEF!|M,p+01BQ3b!|P3b!|P@D!s]$!|S%d!|S4!t['!|VJD!|V;d!|VLH!|VS!ze$C!ze/B!ze]!w_$D!wL-!ze3C!ze+C!ze+C!ze+C!ze&!tJXF!tO$!vh-!tJ3D!tJ+D!tJ+D!tJ+DO1O5!|/JJ!|/&H!|/B!wX$EO2S3e!|/&f!|/vI!|/,f!tD$!|/&G!|/,G!|/2G!|/%e!|/EJ!|/1FQ3e!|/3e!|/@H!s]$!|/%g!|/8G!|/MH!|/;g!|/LL!|/S!zGT!uh$G!u$&F!zG$1Zg01;eS3!u<'Q1Z!s}&!s6+Q2yg01=5S3i!t4C!x4-8p+01I!sl%!w^%z!s3$Q!%3x'1KO2S3j!s/$!#uD2!xP$!$3D@!|R1H!|R+H!|R+H!|R+H!|RNN!|R&L!|RBK!uW$O2S3!$pX%3l!|RvM!|R,l!tD$!|R&K!|R,K!|R2K!|R%k!|REN!|R1JQ3!$pm23k!|R@L!s]$!|R%m!|R8K!|RML!|R;m!|RLP!|RO!sL%f0Q!{c%J!{c2K!{c'Q!{^LJ!{^'!v6$K!{^/KQ!{P>M!$;nB!td,L!tdUK!td'!sg&!td-L!td?N!$5g>!}41L!}4+L!}4+L!}4+L!}4NR!}4&P!}4BO!uG$O2S3n!}4&o!}4vQ!}4,o!tD$!}4&O!}4,O!}42O!}4%n!}4ER!}41NQ3n!}43n!}4@P!s]$!}4%p!}48O!}4MP!}4;p!}4LT!}4W!{A,N!{AUN!{A'!v%$O!{A/O!{A?Q!$>&B!tRNO!tR'Q!ve%!tR-P!tR?R!$8;<!|k1P!|k+P!|k+P!|k+P!|kNV!|k&T!|kBS!uE$O2S3q!|k&r!|kvU!|k,r!tD$!|k&S!|k,S!|k2S!|k%q!|kEV!|k1RQ3q!|k3q!|k@T!s]$!|k%s!|k8S!|kMT!|k;s!|kLX!#:yW!{/OQ!{/'!xm$R!{//S!{/?U!$@DA!uw$!sg?V!$@E:!{n1T!{n+T!{n+T!{n+T!{nNZ!{n&X!{nBW!uU$O2S3t!{n&u!{nvY!{n,u!tD$!{n&W!{n,W!{n2W!{n%t!{nEZ!{n1VQ3t!{n3t!{n@X!s]$!{n%v!{n8W!{nMX!{n;v!{nL\!{nYz!ut&!zD=Y!zDIW!zD+W!zD+W!zD+WO1O5f0!sZ2X!sZ+X!sZ+X!sZ+X!zx$!v,&D!$6p'!tb$O1O2Q1zQ1V!%/U,2S3w!v_,!sX+1!sX,!%0%7!#vk&!sM-4!sM2g01>@S3xQ1!#Yj&!$g9$!s5%!sR&1S3y!s~0mg01?OS3zg01?oS3{Q1Dg01@OS3|!sm/!y[%}g01AkS3~!sA/S40O2Q1mQ3zQ!sf$Q!sa%!tA'O2S4!sM$2Q!s_%!tZ+43O2S4!$q<%1[Q1\Q!sr%[Q42Q3}!y3,!#bEK_!~}&]!~}B\p!|o%S45!~}%46!~}v^!~}+46!tD$!~}&\!~},\!~}2\!w{$45!~}E_!~}1[Q45!~}2!uR%!~}<]!s]$!xH$47!~}8\!~}M]!~}:!t$$!~}Ia!#Y<Q!}&5[!|%$!|p=\!|pI\!|p9Q!|k/!wn%!|\3!{j3!sO'!w'%8Q!|H+!s<$S49O2Q!{g29!{g+48!{g0!uH8]!uHI]!uHF]!uHK!xY+S4:!uH,!s<$S4;!uH5;!uH,:O!~/Sc!~/&a!~/B`p+01^O2S4<!~/&=!~/vb!~/,=!tD$!~/&`!~/,`!~/2`!~/%<O!~/Dc!~/1_Q4<!~/3<!~/@a!s]$!w`%>!~/8`!~/Ma!~/;>!~/Le!~/_!uz%!{EI`!{EF`!{EK`!{E,?!{E,!%ol$4@!{E5@!{E,?O!}e=2!vs'!twCa!twK!wh+S4A!tw,!s<$S4B!tw5B!tw,A!}<Rg!}<&e!}<Bdp+01bO2S4!$bI%4D!}<vf!}<,D!tD$!}<&d!}<,d!}<2d!}<%C!}<Eg!}<1cQ4!$b^24C!}<@e!s]$!w^%E!}<8d!}<Me!}<;E!}<Li!}<_!zt$c!ztFd!ztKd!zt,F!zt,!s<$S4G!zt5G!zt,F!|k2!tN/e!tNK!vp+S4H!tN,!s<$S4I!tN5I!tN,H!|BPk!|B&i!|BB!tN$fO2S4J!|B&K!|Bvj!|B,K!tD$!|B&h!|B,h!|B2h!|B%J!|BEk!|B1gQ4J!|B3J!|B@i!s]$!w\%L!|B8h!|BMi!|B;L!|BLm!|BU!zK/g!zKKh!zK,M!zK,!s<$S4N!zK5N!zK,M!{q0!t/;!v&+S4O!t/,!s<$S4P!t/5P!t/,O!{RNo!{R&m!{RBlp+01jO2S4Q!{R&R!{Rvn!{R,!s6$l!{R&l!{R,l!{R2l!{R%Q!{REo!{R1kQ4Q!{R3Q!{R@m!s]$!wZ%S!{R8l!{RMm!{R;S!{RK21!#8nX!z+7k!t\'!z%,!s9&!y~2!sE+l!sE&!#UI%!sx4l!uV+!{R'!sf1m!sfB!v>,!{1J23!{1%21!{1A!#Q#$nO2S4T!{1&U!{1u22!{1,U!tD$!{1%20!{1+20!{1120!{1%T!{1D!#fe'!{1&oQ4T!{13T!{1?!#Hr$o!{1%V!{17!t[$!{1I21!{1;V!{1L5!{1S!yc1o!ycA!vx%!yc%g01CIS4WQ1!#W$/2!sg&D!$XD$!yf%!$qW:f0!$qJ'!xY$!t&$7i241z!tr$4frQ3wfEO6!st,2!$rM<3w!su0!ty%7Q!tr01!t7+!tr04!$f-1!th,!sW$3!sq%!tc&o!#NN+fB!tj/3!$ft2!sN+!st02!tg72!t6+!tg05!$[|1!tg,!sW$4!tg0l!#Ey+f?!tg/4!$\j2!sN+!st0!u]&g01Ce!}^C5flushp,2ra!}k2,2HH!|u%1ZQ1[!s?&spO2S4X!s7$2spQ1dO2S4YO2S4Z!sR+Q1\p,1SO2S4[!s5$!tI$!&<v<!s+%QO1S4!#\T$!s$0S4]O2!t7&^O2S4_!t7'^!{\$!y^&!{V%1m!yo,3w!s^&O2S4`!tl/!xO+!s[,K!s[7a!s[1M!s[3!wT+!#j<$!#Jw'2!sj-b!sj0!%/E&!sj+!%/V-!s[,c!s[0!&I0'2S4d!s^&!s:'!vt4!#U7%e!v['fO2S4g!v^&hO2S4i!t'/g01E9S4j!#4u%!tf+!s8+Q44O2S4k!tj+l!uD-!#5T&O2S4m!wW$!#5i/!{z$3yO2S4n!x2+oO2S4!y]$qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4!wO$ZQ4ZQ4w!#;:I;!#;:%9!#;:A8p+026O2S4x!#;:%y!#;:u:!#;:+y!tD$!#;:%8!#;:+8!#;:18!#;:$x!#;:D;O!#;:-27Q4x!#;:2x!#;:?9!s]$!#;:$z!#;:78!#;:L9!#;::z!#;:K=!#;:Q!y-%1ZQ4_Q4v!y7J?!y7&=!y7B<!x-$O2S4{!y7&|!y7v>!y7,|!tD$!y7&<!y7,<!y72<!y7%{!y7E?!y71;Q4{!y73{!y7@=!s]$!y7%}!y78<!y7M=!y7;}!y7LA!y7S!y-$1ZQ4`Q4u!y7JC!y7&A!y7B@!x-$O2S4~!y7%50!y7v!&Hw+5!xB$@!y7&@!y7,@!y72!&Hy$4~!y7EC!y71?Q4~!y73~!y7@A!s]$!y7$51!y78@!y7MA!y7:!t$$!y7IE!y7S!y-$1ZQ4aQ4t!y7JG!y7&E!y7BD!x-$O2S52!y7&3!y7v!&?N+53!tD$!y7&D!y7,D!y72!&?Z$52!y7EG!y71CQ52!y72!uR%!y7<!tY$!&?f$54!y78D!y7M!&?l:!t$$!y7II!y7S!y-$1ZQ4bQ4s!y7JK!y7&I!y7BH!x-$O2S5!$'@%5!$'@u2!&=A+56!tD$!y7&H!y7,H!y72!&=M$5!$'@D2K!y71GQ5!$'@25!$'@?2I!s]$!y7%!$'@72H!y7M!&=_:5!$'@K2!&=bR!y-%1ZQ4cQ4r!y7JO!y7&M!y7BL!x-$O2S58!y7&9!y7v!&<S+59!tD$!y7&L!y7,L!y72!&<_$58!y7EO!y71KQ58!y738!y7@M!s]$!y7%:!y78L!y7M!&<q:!t$$!y7I!&<tR!y-%1ZQ4iQ4q!y7JS!y7&Q!y7BP!x-$O2S5;!y7&<!y7vR!y7,<!tD$!y7&P!y7,P!y72P!y7%;!y7ES!y71OQ5;!y73;!y7@Q!s]$!y7%=!y78P!y7MQ!y7;=!y7LU!y7S!y-$1ZQ4lQ4p!y7JW!y7&U!y7BT!x-$O2S5!&ic%5?!y7vV!y7,?!tD$!y7&T!y7,T!y72T!y7%>!y7EW!y71SQ5>!y73>!y7@U!s]$!y7%@!y78T!y7MU!y7;@!y7LY!y7SlQ4pp+02A!%ciQ!v\$!wf$!#dw%U!$I8&!s0%2!s0'!uQ,?Q1Z!#bL+W!%YHD!t,$O1!%YK,!s8+!%L;,!ss&!%Lx8!si41!si>!%Ap8!si42!si3N!si+!%8,6!sT'!%80+!sR$!sI$!sE-!%/$+!sB5!x}$!$t|S2X!tc&!sn+!$|E12V!wz+V!wz+V!wz+VO!%ctTp+02\!#3F%Z!#3FAY!tm$O2S5A!#3F%B!#3Fu!&7?+5B!tD$!#3F%Y!#3F+Y!#3F1!$O8$5A!#3FD\!#3F0XQ5A!#3F2A!#3F?Z!s]$!#3F$C!#3F7Y!#3FL!&7]:!t$$!#3FH!&7`R!|M+Y!~,IX!~,4X!}B6Z!~,?Y!~,4Y!si9!~,=Y!~,4Y!~,6Z!~,<Y!~,4Z!}i/Y!~,1!sB4!~,Z[!tc&!sn+!~,3Y!~,+Y!~,+Y!~,+YO!%e6:!t'$!w9?Z!w94Z!w96[!w9?Z!w94Z!w96[!w9<Z!w94[!vu/Z!w91!sB4!w9Z\!tc&!sn+!w93Z!w9+Z!w9+Z!w9+ZO!%eoRp+02`!#6>%^!#6>A]!tk$O2S5D!#6>%E!#6>u!&>6+5E!tD$!#6>%]!#6>+]!#6>1!$RA$5DO!#6>C`!#6>0\Q5D!#6>2D!#6>?^!s]$!#6>$F!#6>7]!#6>L!&>T:!t$$!#6>Hb!#6>Z]!}6?\!}64\!}66^!}6?]!}64]!}66^!}6<]!}64^!|r/]!}61!sB4!}6Z_!tc&!sn+!}63]!}6+]!}6+]!}6+]O!%g$8!t%$!vL?^!vL4^!vL6_!vL<^!vL4_!v0/^!vL1!sB4!vLZ`!tc&!sn+!vL3^!vL+^!vL+^!vL+^O!%gXPp+02d!#4Z%b!#4ZAa!ti$O2S5G!#4Z%H!#4Zu!&Cj+5H!tD$!#4Z%a!#4Z+a!#4Z1!$U]$5G!#4ZDd!#4Z0`Q5G!#4Z2G!#4Z?b!s]$!#4Z$I!#4Z7a!#4ZL!&D0:!t$$!#4ZHf!#4ZZa!|I?`!|I4`!|I6b!|I<a!|I4b!|,/a!|I1!sB4!|IZc!tc&!sn+!|I3a!|I+a!|I+a!|I+aO!%h`6!t#$!u_<b!u_4c!uC/b!u_1!sB4!u_Zd!tc&!sn+!u_3b!u_+b!u_+b!u_+bO!%i/Np+02h!#3$%f!#3$Ae!tg$O2S5!$TN%5!$TNu2!&H>+5K!tD$!#3$%e!#3$+e!#3$1!$XA$5!$TND2h!#3$0dQ5!$TN25!$TN?2f!s]$!#3$$!$TN72e!#3$L!&H\:5!$TNK2!&H_R!{\+e!{\<d!{\4f!{@/e!{\1!sB4!{\Zg!ss$!sn-!{\3e!{\+e!{\+e!{\+eO!%j'4!s}%!tm-f!u11!sB4!u1Z!sf$g!sn-!u13f!u1+f!u1+f!u1+fO!%jLO2l!}e&j!}eBi!te$O2S5M!}e&N!}ev!&Kw+5!{e$i!}e&i!}e,i!}e2!&L'$5M!}eEl!}e1hQ5M!}e3M!}e@j!s]$!}e%O!}e8i!}eM!&L=:!t$$!}eI!&L@R!{-+i!zj/h!{-1j!sB/i!{-]k!ss$!sn-!{-3i!{-+i!{-+i!{-+iO!%k#22k!th/j!th]l!ss$!sn-!th3j!th+j!th+j!th+jO!%k#M30!|n&n!|nBm!tc$O2S5P!|n&Q!|nvo!|n,Q!tD$!|n&m!|n,m!|n2m!|n%P!|nD30!|n1lQ5P!|n3P!|n@!s'$l!|n%R!|n8m!|nMn!|n;R!|nK32!|nS!ze$m!ze/l!ze]o!yM%!wL,!ze3m!ze+m!ze+m!ze+mO!%k#\3!t-$o!vh-!tJ3n!tJ+n!tJ+n!tJ+n!%DhL34!|/%32!|/A3!t;$oO2S5!&RV%5T!|/u33!|/,T!tD$!|/%31!|/+31!|/131!|/%S!|/E4!|/030Q5!&Rk25S!|/?32!|u&O1S5U!|/7!t[$!|/I32!|/;U!|/L6!|/S!zGT!uh$!ym&30!%k#%!%b=$32!vE$!sx&!s6+!%N_N!vM$8p+033!sg%!wT%z!s3$!%FX=34!%jgM!tf$!|:$!s0%2!tz+!wM+!|:K8!|:&6!|:B5!uI$O2S5!&NM%5W!|:v7!|:,W!tD$!|:&5!|:,5!|:25!|:%V!|:E8!|:14Q5!&Nb25V!|:@6!s]$!|:%X!|:85!|:M6!|:;X!|:L:!|:O!sL%!%jg&34!{P25!{PU4!{P'!v6$5!{P/5!{P?7!%jgK36!tdU5!td'7!sg%!td-6!td?8!%jgK!td$!}4%6!}4+6!}4+6!}4N<!}4&:!}4B9!uG$O2S5!&Lh%5Z!}4v;!}4,Z!tD$!}4&9!}4,9!}429!}4%Y!}4E<!}418Q5!&L}25Y!}4@!vG$8!}4%[!}489!}4M:!}4;[!}4L>!}4W!{A,8!{AU8!{A'!v%$9!{A/9!{A?;!%jgl!w&$!tR$;!ve%!tR-:!tR?<!%jgI3:!|k+:!|k+:!|k+:!|kN@!|k&>!|kB=!uE$O2S5!&L&%5]!|kv?!|k,]!tD$!|k&=!|k,=!|k2=!|k%\!|kE@!|k1<Q5!&L?25\!|k@>!s]$!|k%^!|k8=!|kM>!|k;!&LKK3B!#:yW!{/O;!{/'!xm$<!{//=!{/??!%jgD3>!sg?@!%cIG3>!{n+>!{n+>!{n+>!{nND!{n&B!{nB!uU%O2S5!&KJ%5!&KJu3C!{n,`!tD$!{n&A!{n,A!{n2A!{n%!&KVD3D!{n1@Q5!&KY25!&KY?3B!s]$!{n%a!{n8A!{nMB!{n;!&K_K3F!{nY!zD$@!zD?C!zDIA!zD+A!zD+A!zD+AO1O5g01F@S5b!xwC!%&g@!'+C&!s%%LO1S5cO1S5dO1S5eO1S5fg01GPS5gg01H;S5hQ5f!sV&5fO1S5iO1S5jO!+DQ$I!+Ac$5kQ2^O2S5lg01HSS5mg01I8S5n!x{$hQ3zQ1^g01IWS5oQ5fQ5kg01J9S5p!sH$kO2S5qQ5jQ2^Q!s:%!sw%rO<g01JSS5s!%3D1!xf'S5tO1!%&8&zQ5tO1O2Q5sQ41O1S5u!sA&42O2S5vg01K8S5wQ1VQ1cO2S5x!%+-%1VO2S5y!%%a&c!uX&\Q1d!xb'!s+%S5z!sK'!sY${g01K`S5|g01L<S5}!t&%f1O3pB0000i252Ha!yU$5S5~Q5{Q5|!si'!t'/125S60Q!tl&jO2S61Q!ta,j!ta,k!ta262!s|&!tL&j!tL,!tF&63!tF1k!tF34!tF'eO2S65!tF-e!tF,f!tF36!tF1e!tF57!tF1f!tF38Q2dg01L`S69O1g01MLS6:Q!s3'lS6;Q1D!s3$NJS6<!s3+hS6=g01OLS6>!s;'P7S6?g01PVS6@Q6@g01Q6S6Ag01QVS6B!%qD$RAS6C!z6+6!s9$dS6EQ!s<%!z8$6FO4g01SKS6GO7g01SkQ!t6&Q6AO2S6Hg01TMf0f2Q5pQ2<g01U?S6IO2S6JQ!+;$%1U_f0f2O2Q6IO3dg01VKQ1DQ1\f1O3O4S6Ki264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5lf0i297__arith!s<$9i2:8__sat177!s8$:i2;!s8'8!s8$;i2<!s8'9!s8$<i2=!s8&80!s8$=i2>!s8'1!s8$>i2?!s8'2!s8$?i2@5cstr!sY%@i2A4cstr!s4$AO4O>Q2z!#4O$g01VjS6L!uh$Dg01WGS6Mg01WcS6N!s<%O2S6OQ5fg01XC!#4\$1S!#4i&!#51,O6S6Pg01YPS6Q!sa%!yg$\O4S6RO4S6SO3g01Z0S6T!sF&6SO3!#7>$1!%31$!#{2%g01ZMS6UQ1<f0O2S6V!{I%6VQ4gO2O2S6Wf4f1f2f1!sG%XO2i2B2Hx!{=$B!s+$!t#$6W!#8?/F!#8?0!sQ$1123Q!#7`c5iQ5gQ5h!s/$!#6~,`O1S6Y!zs&ZQ5mQ!#6t0Q5oQ5iQ6Y!#6V%6YO2!#6g&rO<Q!#6W4!&WH%S6[!#6W-6!%rk$5uQ5vQ5xQ5zQ5~Q60Q61Q62Q63Q64Q65Q66Q67Q!~5$!}{$Q!~'&Q!}~&Q!}y&Q6=!|_,?Q!}e$Q6AQ!}[$!}@&!tz$6EQ6FO4Q6GO7Q6HQ6K!|8%!|+%!{{&6Zf!zM%!{@%:!{X%!{L%!{@%!{4%!{$%!zw%!zo6Q!zj'Q6MQ6O!vW$PQ!yu%\O3Q!yp,\!yp1!%:E+!yb/k!yb%]f6f1Q6X!#?&%!yT/]!yT0H!yT:g01[7!x~%!yT,!|04p,2HLO8!#Ba$g01\HS6!'\U%!y3$!#Br$g01\h!srM^!%A{'g01^9!s_Q!%>p,g01_M!u9QQ6!$E|+!u9&`!u9'`a!tXR!%A#+g01b3!sdR!%?~,g01cC!seKg01dSS6a!tS'!#F<&O2!uY&4!&Em%2g01dm!#3%`!#Hs$!}g$!s;$O2!%GE$FRp,1KO2!t3$f:!$#1$3O!$1p:3NO1p+02DO7g01gGS6b!sY,m!wX3cQ5d!#Jb+NO1!#F'%hJ!s[&P!t6<O!t6%EO7Q!t1+P!t101\O2S6dQ5j!#Ir9O!#Ir%5!%Ll%6d!s+$!st'Rf0!sb=!$q\&5!}E$4f0!#8m-iVS6!$52+O1S6fO6!t#,Q!tr,!t-<!&I|&5g01j7!x0&3HW!&h]%!#Em%3!#34$43Q!+e0%4W!%d%-3RO1O1!s8$!%H=$!t+'!&CE$!#Me$S!uE%2O2!$C#$f0O2O2i2C1!#EL$Cp+03FQ3yp+01[O6!sr3R!sr-R!u1%!tX$n!yH$kFS6g!#M?%V!+V&3!+j+&!s7%!+j1%S6h!#Oa%!u[$6UQ1<Q6hO2S6!+h'%6!+h'-;O1S6jO2S6!uy%!t=+W!t=&2^!t8,2^!t3+l!t36lO2S6m!t3&mQ!sx3X!sx'`!sx-`!sx+n!sx6nO2S6o!sx&o!sx4Y!sx'K!sx-!+o`&S6p!sx6pO2S6q!sx&q!sx4!+W$&2b!sx-b!sx+r!sx6rO2S6s!sx&s!sx&g01lMS6t!#PAbIQ5f!#?b%!s2$O2S6u!#5$%!#Gh$v!#?]83I!sI$pQ1!$]N$!#O_$Q5qO<S6w!#?`5!&@b%S6xO1S6y!#?c,x!s>%z!#?f$g01m]S6{!#:{,|Q!%U:%\!s7&}!v@'_!#Kz2~!#@M<{!#55170Q4dQ!sr,`!sr271!#ML%!z}$72!#ML+6!#Nl+6!#Nl273!#ML/6!#Nl474!#ML/6!#Nl275!#BIr1\O2S76Q6EQ6D!#BLCv!#BLNi2D!#J`&3!s8$Di2E!s8'4!s8$Ei2F!s8'5!s8$Fi2G!s8'!tK%G!#C<$S!#LO%AO4!#G7&fQ3HQ5jO1S78O2S79!z>$k!~7$S7:!#G:9!zJ&Q78Q2`!#Vs&`O2O<S7;Q6yQ!z+'Q6|Q!yK>70Q71Q72Q73Q74Q!wapDQ!#QL+`O2!w^C7:!#G+SD!wF%!w:%!w-1<!w-'O@g01nN!#G:%3Ig01oV!#Ni@7=Q6RO4!#Gm&fQ!s7&O2S7>g020jS7?!#>v+!&F7$7@p+03WO2g021LS7AQ1^Q!s;+Q1[!#8b$7@!sH$20S7B!sE,O3Q7B!sx,ZO1O1!#3Z$2Q2<Q!ss%!sE+[!t?%C!tK%!t&'YQ7C!$=wKb!#fo%`!#fo;2<Q1DQ7Bp+03]!tJ,_!tJ%DO2!s?%7!#fy1S7E!}E&F!#g@ua!#g@'7F!t\$!#g@%_!#g@+_O1Q1WQ7DQ7EO!#g4CbO!#g4/^Q7E!#g41!uF%!#g45!v?/!wc-!%aq$7G!v?%^Q7G!tN21S7H!#g]7_!#g]L!&9M'!#g]1!t$$!#g]Hd!$5\O1!z?0!&EG$7Ip!zj$2Q7?p+03[!sG,!&CF$7JO2S7K!z}%!sH%7J!zn$Q7J!s6$O2!v_&!s@%S7LO3S7M!s;&\!sw,^!sw%NO2S7O!{y+p!zA&O2S7P!s}$D!tL%2S7Q!#DW2!&:j$7R!x#%!x^%_!t0,!sE&S!wt2!#Dx$S7T!x}&!sV+b!sV%U!su&!x\$`Q7U!{u3VO3i2H3Hnl!w'$H!vi$p!y1&O2S7W!tw&7!{H$_!t@+X!#?J5!$d~%S7YO1S7!%jr'zQ7Y!s>%[!#8De!#U{$!#8J1g022MS7\Q1Dg022kS7]!um$O2S7^f!#8i'O4S7_!#8n&g023IS7`!#8s8!#92=g023mS7a!tY$!,4/%2S7bQ6EQ!s<&3O2S7c!#9J&2}Q6@O1Q!t:VQ7c!s}$b!sr&S7d!su+!s^Bg024PS7e!sc/fO8O8!#;&:i2I4__x1!|e$Ii2J4__x!|s%J!w=&1^!#`D%7g!s2%!w$$h!z<%f2f3O3S7i!#Bp-!ym$I!s+$J!#5'$m!zd,o!zd%jf>fBO4!#<Mj!#<J$!u-$Hi2K1H!s1$Kf0!#_Z$7G!}i%2S7k!{C+Q7S!{A+lQ7ZQ!zjk!#@32!zW%!yG$m!#@8H7cQ7eQ!yd,!x+:!w|%S7n!wn$!wV$0f0O3!wG%S7of0Q7jO1!w+w!w#,i2L1bn200212L!#3p%11000!s'$f<O1i2M2b!#B%$M!s+$L!#:i&J!#:S&L!#6r&!#4\2pO3!#W4%7N!v{$!#?4G!$v^%3!$v^;f!%`N%7q!#>Su!$vN+7qp+03!$vN%3!$vN+3!$vN%7Sf2!#>RD!$vA03`f!%`@1!uC%3S7r!#>S3!,B#&!#=r3!$v2L3!$v2:!t++!#=vH!$v6O!#\4$S7sg0257S7t!xj$!yB%Op+03\Q7N!yB3u!{n$!#<S0_O1O1f!#;}&!s}'vf;Q7Nf0!#Z\4!#=n%wQ7N!#ZS'25US7xQ7!#O>$g0267S7y!{&'!%08$Q2=!sG'O2!s3$!$}H$Q2<Q!sR,!$QN$!{'J!$ra%3!$ra8f!%hH@S7z!z{Y!$rI'f3p+03!$rH%3!$rH+3!$rH13!&J|$7{Q7!%toD3hO2S7|!{5/dQ7!%tr27!%tr;!tB'f!tB%}O1S7~!{G8eO1O3S80!{JI!$rT%S81!s]%2!{P0!t1$!{LI!$rZ5S83O!#FG?!uj%U!}{%84g026ZS85g027;S86g028DS87!#d\%dg029KS88!u-$g02:PS89!|-$\Q1D!#Zd$\!{q$X!s/'!#Y}'!sH$!#5o$!s1'a!sK'!vz'c!vz$8:!s>'!vO8c!vO';Q2d!#BH$!,6s/g02:mS8<!s0$<5S8=g02=9S8>O4S8?O3S8@g02>>S8AQ2hg02?GS8Bg02@9S8C!$0%0!s%a78O1S8DO1S8EO1S8FO1S8GO1S8HO1S8IO1S8JO1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]g02ABS8^Q1\O1O4S8_Q2\Q86Q!ut'BKg02C=S8`!,;2%!,Po$Q8]O2S8aQ!sa-!x&$!y,$DFS8cg02EOS8dQ8]Q2^Q1UO3S8eQ8dQ8CQ!tR%fg02FVS8g!&2m&J!x+$1S8h!z3&iO2S8j!t#+G4S8k!sw&5!so$!vl+!uG%lO1S8mO1S8nO1S8oO4S8p!uI,6Ig02H=S8qQ8`Q6jg02HoS8rQ1jQ8oO2S8sO2S8t!tq$!sm$uO4S8v!sh/Q8BQ8t!uo/wQ2dQ86!}X%xO3S8yO3S8zO3S8{O3S8|!#Kh5!zg+}O1S8~!#Kh+8}!s>$90!#C|y!#Cr+!#I{W6Q6EQ!#Jo3g02J8S91!#JtW7eQ76!#J7&92O6S93!#J:<!#E4$!~`$^Q1\f0!#ve&f!+v@$S94g02J\S95!#It4!#r^,fWO!$-i$!#EXk!#8w'g02K9S96Q8?!|7%97Q!s4&!yL&2S98O3O1eQ!#6>+!sF$_O4eS99Q85!z/$@Q8bQ8{f!#9x&!sl&aO2Q98O3!se4b!se$:!se-jQ8zQ!#@6$1XQ1DQ6a!#?B&!#w#'UO2S9;!s:$XQ8hO2S9<O2S9=Q1[f0Q6c!#8p'4Q8~Q!zYgp-0p-0Q!#O2%!s%'2\Q69g02L>S9>g02LjS9?!vo%MSS9@Q1D!#nY$9AQ!s?$Q!s:%3LO2S9B!s4'!+Eg%2S9CO3S9DO3g02N<S9EO2!t2%Q9>!sg'!sp15cO2S9F!sp'IO2S9GO3S9HO3Q!sf%!|_%O3O3!|c,\Q1D!s+']Q1Df4O2S9If2!#UF,9Jf!sP'!s;&f3!s625!sj05O2S9Kf5!sj,!s$%!}wBg02NhS9L!#VLVOLS9M!s1&oS9N!t[$b!#VJ&7O2S9OO3S9PQ9O!vt$PRS9Q!#Oy-!~J?!t%$Q7c!#ic%4!x8$RO3S9SQ9QQ9P!sl&O7S9T!#WRAg02Q9S9U!#4qW!u%/S9Vg02Q]S9W!s[7f7O6S9X!#Y2D!tY^!v|$4\!#li'S9YQ!t\:8O6S9ZO7S9[!#Zk`6!#[j,!#=l%2S9\!tP+]!t,`!xX%9\!#s~&!&Im1QO1S9!%Sf$1O1S9_O2S9`O3S9a!xw$O!tU+b!tU+!{7V!z/3!#5?$cO3S9d!t6$!tt%!{L'9\O3S9e!sS&!#5^$fO3!tZ+g!t;Be!sz,7cQ6FO3S9h!{9+O8!s$'!#:x@!#]|$i2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__x!$-Q$Pi2Q4__p!#^j$Qi2R4__p!#7T$R!#6d8!#8P+Wf1f3O2S9if3O2!#<9$[Q1mf0!}S&jQ9iO2!$-J,f!y=$kf6!s:&]f8O2S9l!#<{%5!sh+6Q9_O2f7O2!t>+f!,p[$!tH&6f7O2S9m!w/$!s]%9m!sL%2^!#L?-!s+>!#`^'!s+$N!s+$O!s+$P!s+$Q!s+$Rf0Q4^Q4h!#Pv%!$%-'s!+Hd+fGp!'P`&ep,4HFR0p,5HK176O<!#>eq!#<V$1\O2S9nQ6eQ1XO1S9oO6!wa,97!vJ+!#>2%!wV$p!vL&S9q!sO'p!sp&r!s]&!v['!#>Z3jO4eS9s!#>Z,pQ8yg02RAS9t!sQ+!$7S$8:Q8:fD!#>x%8:!yQ$!#lG0!&y4$9u!#`i$!#>[nQ7nQ7of0!t:+40!t:%v!#akrQ6^!uS$!$3l$zQ2^Q3zQ5dO1S9wO2S9xO2S9yO2g02SLS9zQ8:Q9yQ5g!{x+Q8:O2S9{Q1!sq$9yO2S9|!|,%!s<+!t//1|O2S9}O2S9~O2S:0!t+%oS:1Q9{Q9|Q9{Q:0g02TXS:2!s:${Q5pp-0Q9{O2O3Q5m!~+'^Q1Df!$,#$3!s4%!#=T$U>S:3Q7gO1i2S1y!sG$S!sM%S:4!xM%!$%E%8:O2Q9yQ9~g02U\S:5!#3721D!u7$!t7-!s19_!sS&!s~$g02VBS:6!ta+VeS:7Q1_!#k~$O4O2i2T1m!sc$Ti2U1n!s1$US:8!vK$V!$2s&VO2S:9Q9xQ9}Q!tl9z!tlFz!tl/Q!tg'Q:7Q1z!tb,!t]%!tX':Q2^!$Ls$Q9wQ1|g02WIS:;!$,A%!s%%3zQ3!tO;5n!t>&3zf0O!#YW&3S:<Q5dQ1|!uZ'|O2S:=O<S:>OBOBO<O6!|\N!$3e$9}O!$3b,!s4$!$3b$9~!#6J0!$3_/9}!$3_2!$3\/!sb0125!#Q$v!#Aq99V!#t?Eg02WnS:?Q!$4S+!yF$@Q10!,w;$3S:A!#=Z&:BO7S:C!#?;':C!#<}BS:!xU%!#;F&0O2S:EQ1^f0Q1kO2S:FO2S:G!~M$kQ1^f1!$C'%!#:D-S:H!#4}-2O1O1S:Ip!#bX$!#5&di2V!$5^&!u4%Vi2W!s8'!$Zx$W!s+$!$R-+3O6O8Q25Q6:!,P_$:JQ:J!#b>&?Q:JO1S:Kg02XQS:L!#8n%e!#c2%96Q!#`x$gQ!#`sSc!#`~3Q9u!#`d?!'4,%S:M!#`d8Q8<O3Q8=Q8>O4S:N!#S|$:O!#;S$1Q5dO4g02YRS:PQ:J!x3%QO3!#T]'Z4S:Rf0O1Q96Q:NQ8oO2O3O2i2X2bs!xx$X!#<A5pO4eS:S!#<A,vQ8x!#;{0^Q6^f0Q6!yB$T!uk$!#l_':U!sR2!$0;'!sG%!#<?k!#4W$!}P4_!}PC!#}z,7d!#F8H!t:&1^f0f!wz$VQ7h!#|p:nQ9vfCO!$>0$!#=lr!w9%WQ!#=L$6k!vlo!#5;T!#3|,!#5F^Q!#5A$:@Q1<O3S:X!#K#,!#^qD!#4V06!#4V3f0Q9vp+03fO2S:Y!w]qO3S:ZO6S:[g02[1S:\Q1j!#Au$:]g02\:S:^!s9%!wql!$B8_!$Fh%!#9L$j!$B8D!$]e%jO2!$B@m:_!v\%S:`!v40!$q?%WQ1j!$S_+S:aO2S:b!#>E+:a!#>E'!#E[$!sH%c!#>P0S:d!#>S/:a!$K43:e!#>V/!sh0!sF$f!#aFa!|eY92!#Z7Y9V!#YZ:3O6S:gO7S:h!}iC!#_5A]!}'%!}h+0Q1a!#?x$iO2Q!#^wL!~X&i!#@U'jO7S:k!#VKIQS:l!#U]&!$0\$!#jG$:m!~k%f2O2S:n!#@r$g02]lQ1fO1S:of2!yS$f2Q!-C\$!#T,9QS:pf0Q1^Q:I!#AK%qQ:If?!#@n$!$5ejV!s+$!#@V1S:rO6Q1^!#S,&tO2S:s!s4'uO2S:!s9$u!#=S3vO4S:ve!#=S,!#r#'!#RU5:!'6S$S:w!#=1%!sI/:m!#=Fp!{t~!{:/2!yWK!t^&:mQ:nQ7r!xu;!xr%9v!xr&xQ9vf=!#9D$4S:y!s~$!#={l:WQ:ZO6Q:]Q!xr%!wn%sQ98O3S:z!x_4wO4eg02^I!x^%O2S:{O6!s$,g02^jS:|!s[/!#xG%_Q8|O3O4S:}eQ:}g02`2S:~!sB$!t3'eQ:NO3S;0!s['w!s/'!#y6'!#z%'!#zq%Q!#{{&Q8_!#y;+O3S;!s,&2!s,%3f0O4Q!th+eQ:NQ;3O4S;4eQ;4g02aAS;5!$'{%!$'x$hQ2OO2S;6Q!+/J&!sD2]O2S;7Q1YO3S;8!sG6QO2S;9!$-6%dO1O3S;:!sN6TO2S;;!sN&c!sN%<Q5|O2S;=O2S;>!$Nb$aQ;5Q;8Q;>p+03^!s4$:Q;!y8$`!s4$<Q5|p!$JM$L!#oT'!t?+;6Q1N!#K@+h!#K@Td!#KK3Q7{!#K@?!'Vw%S;?!#K@F;@Q8]!$9I2;7!u,&;@Q8f!sD49!sD-CQ8lO1S;A!sL4;!sL-u!sD&5|!$14&S;BeQ;Beg02a\Q;@!w_&\Q6N!#:#$beS;CO2S;DQ!%%N$;CQ1KQ8]O4Q2\Q!s=0VQ8f!s=6RQ;A!s=6UQ8uO4Q2dQ;!v;-S;EO3S;FeS;GQ;FQ;5Q1ZQ4[Q1!$yb$!#m#2!s%~!s%g;!#ni&!s$MS;HO1S;I!sPE!s$?S;JO1S;KO2S;LO2S;M!y&$!#bY&1XO2S;NQ1^Q1XQ!sM%!~S$P!sM&4d!sB$!{o'!sH%!~6$R!so/!{P%2S;S!$S:%e!sQ&!~9$U!sQ3dO2S;V!sQ&dQ1IQ!uc%WO2S;!ta$Y!tu07}O2S;ZQ1^Q7}!sU$IO1S;[O2S;\O2S;]!sU08!}#$^Q1^Q8!u&'_O2S;`!#3[%aO2S;bO2S;cO2S;!t]$!u5$fQ;5Q4[Q;L!$0@5!$;R&;gO1S;h!t;&3zQ;g!s>%i!#=O~!#=OA!#=,-V!#C\I;j!#C\&ZQ:Ef!u:$kQ9k!#B~5;lf0Q4!}2$p+01h!#Sxs;hQ!v^~!v^E!#Hn9:g!$#xP]O2O3Q9Q!#I&0b!#:r$m!#Sq'!$W_J!#PM+!{+%n!#I7&;o!#BWO1Zf!%5{$mf0Q!'J@'!#Hj$!|0'p!#Bn74[!xb|O4S;qQ;5Q;PQ;e!s/$NQ;O!xyn!$2C=!$17,B!s/'CQ9GO3S;rO3S;s!$0|1S;t!$0}7!$0I&2!$0Y99I!$0O2!$1<;!sg39KO4!sc3S;u!{1Z!$+wK11Q1!'NV$!z''vQ9XO7S;w!$-B~!vK$^!tD-xQ9ZO7S;y!tDw9\!$1;0;z!#T|:9O6S;{O7S;|!$-Qe7bQ9`O3S;}Q9QQ!$/V+;~!~rJ!vL$!$,I%cQ7bO3S<0!#3_&!$+OM!s+$N!s+$O!s+$P!#38%B012Ri2Y4__p!#}-$Y!|Y<!#<a&f4O2S<1f5O2S<2Q1ZQ<1f7O2S<!#EZ$[f4f2O2S<4f9O2S<5!#4;%4!$'k$!s]$6!#?z&Wf4!s8%7!$'H?!$'BI!s+$Yf0Q4Y!$'K$!%88,!$'T2p!+Om&hp+01l!$'G{!#58~Q!#4VQ4!$>1/3O2S<8f4!#3{-S<9!#4c54!t+84Q9IO4S<:!si/S<;!sn%<!#4iY;v!}S;6O6S<=O7S<>!#3+Y;x!#53$<?!#a>ZZ!#=\C9QQ!#>;'S<@O7S<A!#3R_!$<+%!$o4'<B!#3DH<0Q6EQ!#?,'!#36_!#30%!#3$?!~}'!ym$C!#3+$!s=$<Cf6O2S<EQ1Zf8Q1[f!'^/%<FO2S<G!$7u%!sW$HQ1^Q<7Q;K!~nZ!~h4X!~h8!~d<4HFR0O;!~cqO4S<IQ;5Q;RQ;dQ;5Q4dQ;Q!~zkQ;jQ!#I'$!u]-+01T!#I0~!#I0~!#I0sS!}M2JO7S<K!|V+!#H0Y9j!{-&LO2S<MQ!#G}:d!w\~!yt&N!yt$UQ;c!s/$SQ;T!ytt1^p+04!}r%!s0$p+03k!yz~!yz~!yzu!#O#$!#O^6!ytX^f0!#Nv&!ym:!#YX&42!wU~!ys$O!yj$YQ;b!s/$VQ;X!ysz1Q1fO2S<P!s3$p+03j!yv~!yv~!yvX:j!#V+WW!#M^'!y~[f!#Uv,W!$'k0!z,51!z,%!wdyO4S<Q!y|$]Q;!#lr$ZQ;\!z,v!$;g+!/?l$<R!#t8$<SQ<Rp+03i!z8~!z8~!z8YB!z8X[!z8^:F!z1+[!z1?Q<RO2!wY{O4S<T!y|$`Q5|!s/$^Q;_!#Ns~!#]&4!$g2$dO2Q;rO3S<U!#\|2<V!$f{8!#NL1<:O4!$g'-!#O,5<9O4S<WO4!$GL\<=!$b}~!$b}%e!#[a+<XQ!$d@G!$c%c9Q!#M{-Y!#ZAO!#g@&!#ZA$Z!sl+[!#N4~!#N4%:Ef!&Zl%<1!$^i&<1f8O2S<\Q<!%v/&1m!#Ya&]!#Mqj^Q4hQ4!-'--1S!#{T'!#6U&^!#{p+p!,7A&!#N0'3h!#N%rS<_!#g{~!}z9g02cnS<`!s1%dWQ1DQ8g!$;m&<a!~B'eO2S<bO3Q<U!$r@3S<c!~D>9If6!~+26!#Ze%6O2S<dO4S<eO4S<f!~a@!sk3!#h]&9Kf6!#Zc-g!#hP%<h!#30B!|,A!#h3$`O2S<i!$|j0<j!#Yzy!}C,!tK%!{o$kO3!#Hm/S<lO7S<m!tRZ<XQ;{O7S<n!u;[!$q';:O6S<oO7S<p!#5$_!#hQ'<i!#tT$<k!ur+q!#\0IZ!#\0/S<r!$mnP!#5#3Pi2Z4__x6!s4$Z!#5;K!s%$7rQ1Zf7Q1^Q1mf1!#5K$d!$mG07O2S<sf9!#5\%sf!+s`%1mf5!|7%tf7!$Ez$<t!#ub$<u!#5c=!#5iB!#hL$Z!#5u4S<v!#5x+m!#5x04nQ<RQ!#5o-f@!#5q1fDO>!#5npO4!$5=,!$5C,!vX&g02e8S<w!$5E%i!$5ETe!$5P3Q7}!s/&81!$5#F<xQ8ZO2S<y!wh&y!wh$!xN&!$'w&<wQ<xQ8[O2S<z!sO&z!sO>\O2S<{!sO&{!sO>lO2S<|!sO&|!sO>mO2S<!$cw%<}!#N>$!sO8nO2S<~!sO&~!#GU$!sO73HQ8nO1S=0O2S=1!sW%=1!tQ'!$6y+!s$%S=2eQ=2eg02f=Q<x!$6z%5nQ1DO2S=3Q6Q!$gZ%8ZQ;KO4S=4Q2\Q!s@0[!s@&5!s@4\!s@&6!s@4l!s@&7!s@4mQ;WO4S=8!s@4nQ;[O4S=9!s@3=0!st&:Q2dQ=3O1S=;!y61S=<O2S==eQ==Q1LQ5|eQ5|eg02gG!zh&j!zhUf!zs4!$sn+gO1O1S=>Q!$=>>!sK$!#=R$!{:BQ=;O2S=?eS=@Q=?Q;5g02hQS=A!$B<%i!u=&k!u=Ug!uH4!u=,!+k_$!u:?h!u:LS=BQ6Qg02iZS=CQ2<Q8iQ2hO4S=DO4S=EQ1ZQ!uG-!sU$Q!sP&e!sP&FO4S=G!sP?dQ8fQ8g!/XS$=H!$Lo$=IQ6IO4S=JO4S=K!sfH9O1S=LQ=HO3S=M!sf&NO4S=O!sfH2Q1TO1S=PO1S=QQ=LO3S=R!sn&SO4S=T!snH:O1S=UQ=QO3S=V!sf&!|3$X!sfEhQ=UO3S=Y!s^&ZO4S=[!$:1$=\O2S=]O2S=^O2S=_O2S=`O2!%<$/!#3i'9!|Q$a!%;d%kO2S=!$fq+;5Q!sA$Q1X!sB&c!$:k5!yB&S=dO1S=e!t#&3zQ=d!s>%f!#H;}!#{%,!$/5D!$-4D!$,8D!$+%D!$'FQMQ!#w4$9fO3S=g!#B+&=h!$'Il!#At$S=i!ve<<2Q<3Q<5Q!$&Z+mQ<7!%3@$=j!$&\lS=k!$&_LVp+01jp+01n!$&_+S=l!#A2pS=mQ=eQ!ze}!zb-!$%-D!$$LD!$$,D!$#9D!#~dM9QQ!$lH'S=n!#WY~!t@$DQ<EQ<GQ<HQ1[Q<7!&3U3!#W8\!#~'D!z00!#~'%S=o!z/qO4Q9nQ9o!'P=$!|}+96Q=B!%5s$=!%5s$S=qO2S=r!#Kj$Q=!%5v$!#71%sO2eg02jaS=t!s_$iO2eQ2<p-0Q6T!#8~%=!%JO$kgS=u!#9G/L!sG-S=vO4Q!sl%=v!%b;/101eQ=EeS=wQ;5Q=GQ=`Q;!$6r$\Q6cO2S=xQ1[Q9;!te&y!|ZnQ!$L-b!#6~F!%@e&S=z!$L[I={!tj&;k!x++f!&</%=|O2S=}!z\4QS=~!$&a4VO3S>0!ytqS>1!wI~!wII!$%s,!#W+@d!#3e0>2!#m@O<M!|$%f!%UO$!z@%>3!wC5!$&E4!w@$!%{cqS>5!#S=%!~12]O2S>6!y7%>7!#Vr&Q>6!u,/8O2S>9e!}>&8e!~+7FO3Q!~#;FO3S>:!~#+>:!~#6Ge!}|$KQ=_!#D=3!u,-1XQ=HO2S>;O2S><Q=!&5I%1[Q!#HI$2S>=Q!&fp%2llS>>!tb&jQ1NQ>;O1S>?g02mlS>@Q1WQ1\!sx$O1S>AO4Q6I!/l8$!x<$4Q!$_y$><Q=!,KI%!t+'Q!t#+iQ>?Q5j!sb&S>BO2!#=KpQ!#AH1!#q=2F!$OJ,GO3S>C!#ez&<!yb$D!#E^~!#E^5!$?j:zQ<@O7S>E!#>AM!#FGD!#qi\!#F^'!#xc$!yn%!zj$G!~T+HQ=n!%PdR!#?B3!#Fp0!#Fd=1ZQ<4Q<FO2S>I!#?M%1mf5!$J_$6O2S>J!{u1W!#aU%>K!u6&L!}z%>K!%-62!#GJa!#aK'!#G>M!%OG1S>M!#5+pQ;5Q>=Q>B!|~kQ!%//_>FQ9Q!#m?+!yA;Q>=f!#<Gqg02nLS>N!#4@+;Q5j!#JY~!#J\2!#R@~!#R@Y>H!#Q]s>O!#Q]S!}L%P!#Q]m>QQ!#Pvr!#Ps~!#Ps~!#Ps~!#t:,>G!%bF$>R!#DB/!#P~lS>S!#Q%G1mQ>PQ2^!#Bx%!#Q1dS>TQ!#PRrQ5gg02o\S>U!%s'&!&{l%[!&h{'!#EF$V!&[U+>UQ3zQ1[g0306S>W!s`+!sX'!%Tp%!%<q'>X!&|$-!#8N~!#8NK!%kL+!tq&YQ9Q!&{wE>V!#8^rO4S>ZQ!&{X'>;!&{Q-1mQ>;Q3z!&`5$>[O2S>\O!$Gr$2Ef1g030XS>]!sc-UQ1<f!uI$!w~$_Q1^Q>^Q>\O2S>!+D>%!s<+!t-%!%dO&S>aQ:1Q>_Q>`!sJ3!%Z`,2^O1S>bO2S>cO2Q:3Q>_O1!%_i=:4!tP$!'9Y&!tg%dQ>\Q>c!%]U9m!%]UE!t>'!%]U5m!%]U9>eQ>;Q>;!tX';O2Q>[Q>bQ!%]XM:<!{5-S>f!%]3$f0O4Q>a!#iP5!,PJ%S>gO1S>!$}=,>!$}=$>i!#KDz!#KG4<bQ!#K9+!%~74;r!%}k5S>j!$=qHe!$=qA!%}s26Q<gO4S>kO4O4S>l!$>-Y!#8dE!$n]'9OO3S>mQ!#JZ$n!$oY/!soB\Q6E!#9[&nQ6F!%u^'!$?Q[<X!$sW$>o!sgZ9Y!$2@$>!$1<`!$f;$!%yZ'!sr`!w6&OQ9`!$20$!$@='!#Ol_!#gh$!wqV<0Q7b!wq-!#>G&S>q!#EC_!$2v0!}4;!#Of%mQ1Wf0f3O2S>r!#E=%s!%Ji,mQ>s!#7+'!s[$]f7O2S>t!s3&9O2S>!&y3%!#PR$v!#P~%7Q9_O2S>w!%y`$!#8U$K!$3F%f7!t&$Kf6O!%y5?S>x!#F_K!$3N/!#Px92FR!#:#%?O2S>y!#Q2%spf=p+01Yp+01m!#Q&2=S>z!#<Ipi2[3Hx!#=F$[!#8X%!'8T%O8O4!#j_1!#TY,=p!wk&{O2Q=s!#\<<1NQ>{O1Q!#\}/e!#_C1=IO4!#_k4J!#_k=JO3S>|!#_k+|!#_k5KeS>}Q;5Q=OQ=^!#^;%!#_b/LO2S>~!#Vb%;!'%f&!#_g%L!uX%?0!uK9~O1S?1!#^i,?2!#^i~Q1DQ!#^:~!#^:7!#]s~!#]s_LO2S?3O3S?4!#]s&?5!#WvAG!#L]0!#^E~!#^E/!#^:$!#^%1>K!u;&6!z<&L!#]xqQ!#]5v?0Q?2!#Ke~!#KeL?3Q9QQ>!#KUC?0!#KUrQ!#]0-~!#]0~!#]0~!#]0l?5!#]0s?7!#]0T!|\$8!#]0m?9!#]0~!#]0~!#]0~!#]0~?4!#]0$?:!#]0z?;!#]0J?8!#]0o?<!#]0t!#Xc/~!#Xc2~Q>[O2S?=!#X[,Q!#XV+~!#Vc$?>!#Wj%?=O2S?!,^R%!s<+!so%!#XL'?@Q:1Q?>Q??!sJ3>bO2S?A!#X<$?>!#X<H>dQ?=Q?A!#X1_>e!tN$~!#WX&~!#WX'!#Vw/?@Q>hQ!#VH~Q!#U\,!#TY~>mQ!#A2$B!#OXY?B!#TK9!#OX~!#OX4>r!#7\%C!#OO/?C!#OO+!#N4ZQ!#M?r!s+$!#M88!#M05!uL$D!#C`%{!#Jv,!#Jk9?DO1Q!$'G$=H!se$O1!#ME>M!#ME6N!#ME=NO3S?E!#ME'?E!#ME5OeS?FQ;5Q=TQ=]!#ME6QO2S?!-BE%>~!#ME1Q!um&H!uX9GO1S?I!#ME-J!#ME~!#ME~!#ME~!#MEx!x#$KO3S?L!#ME'M!#H-A4!#ME~!#MEV!u;$!-@f%?6!#ME~!#MEkHQ?J!#ME~!#MEMKQ9QQ?3!#MECH!#ME~?G!#ME~!#ME~!#MEmM!#MEt!$'OU!|\$!$'On?!$'O~!$'O~!$'O~!$'O~Q?L!#ME%!$'O{?!$'OK?!$'Op?T!#ME~[Q?G!#ME1?G!#ME%U!#ME7?G!#ME%V!#ME&UO2S?!,_c%!s<+!so%!#ME+XQ:1Q?VQ?W!sJ3!#ME$Y!#ME%V!#MELUQ?Y!#MEb?GQ?G!#ME%?G!#ME9X!#ME~!#ME~!#ME6KO3S?Z!#MEZZ!#ME~!#MEOQO2S?[!#ME0[!#ME~!#ME~!#ME'!uL$\!#C`%D!#ME-!#Jk9\!#ME+L!se$!#ME@R!#ME6S!#ME=SO3S?]!#ME+]!#ME5TeS?^Q;5Q=XQ=\!#ME6UO2S?_!uM&G!#ME1U!um&`!uX9_O1S?a!#ME-b!#ME~!#ME~!#ME~!#MEx!x#$cO3S?d!#ME'e!#H-AL!#ME~!#MEV!u;$f!z<&N!#ME~!#MEk`Q?b!#ME~!#MEMcQ9QQ?K!#MEC`!#ME~?_!#ME~!#ME~!#MEme!#MEtg!#MET!|\$h!#MEni!#ME~!#ME~!#ME~!#ME~?d!#ME%j!#ME{k!#MEKh!#MEpl!#ME~[Q?_!#ME2_!#ME%m!#ME8_!#ME%n!#ME&mO2S?!-uh%!s<+!so%!#ME+pQ:1Q?nQ?o!sJ3!#ME$q!#ME%n!#MELmQ?q!#MEc_Q?_!#ME&_!#ME9p!#ME~!#ME~!#ME6cO3S?r!#MEZr!#ME~!#MEOUO2S?!$D50?s!#ME~!#ME~!#ME'!uL$t!#C`%\!#ME-!#Jk9t!#ME+Q!se$!#ME@V!#ME6W!#ME=WO3S?u!#ME+u!#ME5XeS?vQ;5Q=[!%k%%1Z!%?[%?_!#M20!%A+$2S?w!uE89<O1S?x!#M2-y!#M2~!#M2~!#M2~!#M2E=h!#G,Ad!#LD~!#LDU!'HF+?f!#LA~!#LAkwQ?y!#LA~!#LAL9fQ9QQ?!+%?BQ?w!#LA~9<Q5jQ!%Bg~!%Bg~!%Bg~!%Bg%!#<2$=g!#F&%z!#F&{{!#F&J=j!#F&p|!#F&~[Q9<!#F&19<!#F&%}!#F&79<!#F&%~!#F&&}O2S@!,[A%!s<+!so%!#F&'@1Q:1Q?~Q@0!sJ3>bO2S@2!#F&%~!#F&L}Q@2!#F&b9<!|q$p!ya$<!#F&8@1!#F&~!#F&~!#F&59fO3S@3!#F&Y@3!#F&~!#F&N8hO2S@4!#F&/@4!#F&~!#F&z!%L5$?t!#Eo-!#CP8=q!#Eo+U!#=r$!#Eo?Y!#Eo6Z!#Eo=ZO3S@5!#Eo'@5!#Eo5[eS@6!%o{3g031?S@7!s~/!%j~$!t%$O2S@8Q=DQ2\Q@8Q=F!s/'J!s/'N!s/'S!s/'W!s/'ZQ2dQ@8O1S@9!%eG0S@:O4S@;eS@<Q@;g032IS@=p,2fxQ1rg033VS@>Q8XQ2\Q2<Q2h!s/36I!s/-dQ!/#%$S@?!t/'@Q2\Q1?Q;CO1Q:PQ;CQ8o!$tX$!s<2CQ=0O1S@A!%gE%!sD%!$t_%@BQ;EQ=<Q@:p+03lQ!%i$MhQ!%i32!%i$+i!%i$Ci!%i$>S@CQ8<!%i%$Q29!+7\%jQ2;g034eS@DQ8^Q2AO1S@EQ2\!u_&3I!tC%!s4&!1=s'@!xF$;Cg035oQ8fQ8^!%gB%=PO1S@GO1S@HO1O2S@I!sg,5cO1S@J!s7-dO1S@K!s7-eO1S@L!s7-fO1S@M!s7-iO1S@N!s7']!s/'s!s/3;A!s8'u!sd,8!th$O!s7-HO1S@P!s7-IO1S@Q!s7-JO1S@R!s7-KO1S@S!s7-LO1S@T!tF4CQ8N!v^/8O!s40P!s40Q!s40R!s40S!s40T!s40U!s40V!s40W!s40X!s40YO1Q2d!zy%3!s$;S@U!s;7VO!sR8WQ2\g0378S@Xg038?S@Y!%kt%5j!tC$MO1!'-5$@XQ!sB%=UQ5jQ@T!s=3Q!sY&78!sY5L!sB&5j!sB5H!su$F!'/+$@X!uS/S@ZQ3H!}s&[Q!%vm$!%xH'!%x7'!%w~'!%wm'!%w\'!%wK'=:Q!%wT13I!'/n%;!2Iv$@\O!%yJ3!%3s&!sB8L!s=85c!s=9d!s=9e!s=9f!s=9i!s=9j!s=878!s=88D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9!w698M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=%!&#d2!s$cS@]!t9$CQ8i!s/'e!s/&=I!s/'M!s/'R!s/'V!s/'YQ2dQ=!#4o/S@^!s,%_Q!#?|'=CO2S@`Q!%y:$!t4%8iO!#3$$`O1S@aO3S@bQ@^!s[&!s%%;CQ1DO2S@cQ5nO2S@dQ;!sq$eQ6QQ!s4$!s/$cQ5nQ6Q!sV%!+?w$O4Q5dO4Q8o!t5&!+I`$@fO9S@gQ;3Q5pQ6Ng039FS@hQ6:!'D]$2S@i!sz$!s9+Q!sU$O4S@jO2Q1FQ@ig03:PS@kQ1rQ!#A&$6IQ@@Q@Bg03;RS@lQ29!#?l%!%7v$@!u,$mQ@:O5S@nQ!'Et&8Q@jO3dQ6Jg03<_S@oQ16!+]#$6f1!+LI+6f2O1f1f0!'e<&Q6Uf3!,E{$U!2WF$O3S@!&_-%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!%c-%S@qQ@p!sB&4O1!t$$!sB&g03==!,B3%3f0n20!#E}&12!s-%0i2\2b!#HD$\i2]2b!+%t$]!s+$US@rQ!uM4@qpB112\!s+$]!s+$US@sf0Q1<Q2:Q1NQ29O1S@t!+xt&9O!,6~&!,&^$2:!uO$Q1<Q@tO2O3d!'Rx%KS@u!2uq$!u&$L!+SN+1Zg03=aS@v!&-R%m!&-RTiQ!#D[2!#DP+j!#DPCj!&-RL@wg03>gS@xQ@gO1S@y!xk%ZQ!2_r&Q!2_m$3?lS@zg03A5Q;Eg03B>O2S@{Q@yO2O2Q2hO3S@|Q!'K,&!y&%S@}!'K9%o!yS'~!#O,,0!vK%CBSA0!#K/%kQ@wQ@gO4!+W&4m!#FL%kQ2;O5SA1!+W,'0!'H7%!uD$DGSA2!uD%A3O2O1g03EJSA4Q@w!se$g03FRSA5!sJ&6O3!+WN%!#Px$!yf$!uI$!x@,Q!x;+n!x;Uj!xF4!x;,k!x;Dk!x;MA7Q!x-0!wU+!wL'40!wL&A8!wL2Q!wG+lQA7!wG:n!wG&l!wG&9!wG4A7Q!w:%QA4QA7!sv&!w$9!+\hH4!-;t%3!-;t$SA:!+\k-B!+\R%SA;O3SA!,@u$!+\USo!+m0%O<SA=Q!+[g+40O2SA!xn$!+[g&l!x%,mO1O1SA?!+[v1A?!+[vBn!s_%@O1SAA!+[v7mO1O3SAB!sA-!+[v=!-:u%SAC!s]%D!s]-UQ!t1$!+[vG4!}i%AEO!+[y0A!0+<%SAG!x++!-1{0!|2140!|2Ul!s1,k!sK&A?!{~@m!{~NH!{~=AEO3SAI!{u<nQAH!{u/!z>-!{[+H!{[/H!s\&!{[3!v@01!v@Um!vK4QA@!s/'C!u}HJQ@yf1!u}5!xo+!#=x&AK!v-<oQAJ!~}941!}`&!1hw$SAL!}`-!vH&J!vH/J!sv&!vH1!~uJ!->b%4!->b$SAMQ!~a%N!~aX43!~O%1O<SAO!~a/4O2SAP!~a-4!++A,!'UE$A!0#}2A!0#}::IO1SA!-FF7!sr$3SAS!~RH!+,c%ATO2SAU!s`%V!~U1!-FRK46!~U%W!~U3X!~U'Y!~U:!{5+3!{5Uo!s1,n!sK&9v!~O?!+>M%AZ!~RJ[Q@yf3!{S51Gf!ug$QAWO3SA\!{P;42!uS&4!uST40!u^4QAQ!uS@1!#4|M]!#4>/M!|t+4!|t']!|t/]!uB%!|t3!v457!v4$!y%%7!~g'^!v=<3!v=&5!v=U!vH5Q:I!vF'U!uzH_!#4295!~u&!ub%SA`!v<+5!v<'_!v</_!sS%!v<0!#40I!-BX%4!-BX$SAa!#40%b!#40X7!#3v$5O<SAc!#40-8O2SAd!#40-4!#40+5!{{%!16T2Ae!#?kA46!s_%fO1SA!16W7!t%$3SAh!#4?H!-AE%SAi!s]%j!#4<0!16`K4!-AK5SAk!#49&l!#499!{229!{2-9!{2'm!{2<!'n\%48!{2U4!s1,3!{%'e!~I@5!~INn!~I0a!{3+8!{3'n!{3/n!uB%!{31!u^/7!u^&9!u^U5!ui4QA!&X}&Ai!uCHo!}j:!#nd%47!|W&p!u]+!'pu&Ao!u]/o!sS%!u]-!}hJ!-C4%4!-C4$SAq!}h&r!}hY;!}V%9O<SAs!}h/<O2SAt!}h/8!}/,!3G1$Au!}h3u!}hC:!s_%vO1SAw!}h8!&uV$Ax!}hI!-Ay%SAy!s]%z!}h1w!}hL!-B#5SA!,&]%SA|!}h:!zS+9!zS&;!zSU7!s1,6!sK'!vM'!0$7$!}??8!}?N}!}?0q!z`+<Q!'z|,4<!u9U8!uD4QA!+G>?!yW%!u,J~!|F/~!xd$!|F1!|13=!|1&;!|1%B0!u`+=Q1N!#y/$B1g03GVSB2Q!s%-!s\%>?g03HYSB3Q5j!#^w%!y<%=Q2!-U:%O3Q?1Q!sH8_!sH,I!sH9a!sH,a!sH9L!sH,x!sH9c!sH'SB4!v$&SB5!$2g'!v3%!uq3!xS+=!xSU9!x^4QA!#Fk&Ay!x8GB6Q@E!x8'B6!w3%@Z!x8>>!x8&<!x8&7!uE+>QB1Q!x'5<Q>?!vN6>!w~D>!w~D>!w~D>!w~D>!w~08!un&!#3{$ef0O1SB9QB5Q@rQ!#f`'BQB!&'q&2A!#fX2B!#fX'B1O!#fX/B:!#?0&H!sP$A!,k4&<!sm$dO3QB1O3SB;Q7tQ1=QB1Q1=!wI5!-L/%4!-L/$SB<!wI+@f0!wH6>!wH9@!wHD@!wHD@!wHD@!wHD@!wH0=!wH+012L!#_s%O6SB>!v#5!04C%4!sZ%SB?!v#+?!wk$!v$4=!v$9?!v$D?!v$D?!v$D?!v$D?!v$0@!#3J'Ap+04:!#?1U?!xm$!up$O<SBBg03IVSBC!,qW`!w{$!t,,Q>;!uB6A!vr&SBDO2SBEf0!&+N44!-Ox%SBFO1SBG!$Pa%3zQBF!s>%H!$N\e1!$=m&!&Y=3\Q1DQ7^f1Q<8O4SBI!$AHB!$@N@aQ!'?J/BJ!$JxH!%}w%M!sj$!&'4'\O3SBKQ>!$A<,!$A/M!uk,1[Q1mf2!&Mr$!vr$L!s:$W!,WM%BMQ1mQ9i!&Uu$!$Jg+!$@[1f0!xn&!%zm%!%zZ'4SBN!tT$!$@WeSBO!s/$AQ7tQ5nQ5jQ5n!$Bi&;!+im'Q1!-4G&USBPQBGQ!y>n!y;4_!$TuH!&Al$!'we'!wqG!wh/Q!&%`&!wi$Q!%zA$BRQ2^O2SBSQBQ!wb$!w\+!wV+!0Pg$BT!wJmU!wJ&3{Q1@QBEO2g03JiSBVQ5jQBDO2O6ODSBW!#4?U@!#7/%?Q>?QBEO3SBX!~g%<SBYQ!#4HfA!t1&@!#8:8B!#4F'ZO2SB[O3SB\!ta&~!sV9_!sV%]O2SB^!#4v7?!#4v&_O1SB`!#4v,_!s>%a!#4v~!#4fD!#49VBKQ?3!#4'a!#3r$!#3i+L!#3i>Q!#3Onb!{'&!#3O5~!#3O'SBc!#3R/dQB`Q!wrn!#3RZ!%p6$!#3R_B!%`E%Be!#3I%f!#3I3Q!#3;ng!w6&!#3;%^O2Q!#36%]!#36&h!#36UAQB2QB\Q?1QB^O3!|z%<SBi!#31gB!#DH+A!#348C!#DH,SBj!#DK8C!#3%'kO2SBlO3SBm!#41$?G!sV9a!sV%nO2SBo!#3Y7!2-<%SBpO1SBq!#3Y,!0[|$Br!#3Y~!#3Y|K!#3YqQ!#3Y~!#3Y/s!{I&!#3Y4?G!#3Y,t!#3Y/uQBqQ!wrn!#3Y[R!#3YgQO2SBv!#3Y%w!#3Y~SBx!w6&!#3Y%o!#3Y+n!#3Y&y!#3YU!~S%mQ?IQBo!#3Y$@O<SBz!#3YgC!#P~/B!#3\8D!#P~CD!#P~,SB{!#Q%8D!#3N'|O2SB}O3SB~!#4{$?_!sV9L!sV$C0O2SC1!#3~7!0VM%SC2O1SC3!#3~+C2!s>%4!#3~~!#3~|c!#3~qU!#3~~!#3~-C!-?E$!#3~7_!#3~+C6!#3~-C7QC3Q!wrn!#3~[j!#3~gUO2SC!&10$SC9!#3~~SC!se%!#3~&C1!#3~'C0!#3~%C;!#3~U!~x%~Q?aQC1!#3~$AO<SC<!#3~gD!#^%2C!#4%8E!#4%CE!#^%CE!#^%,SC=!#^+8E!#3s'>O2SC?O3SC@!#5j$9<!sV9c!sV%AO2SCB!#4K7!-v@&CCO1SCD!#4K,C!s>%E!#4K~!#4K{!,U0,!#4Kg!%0\$!#4K~!#4K'!s5%!#4K69<!#4K,G!#4K/HQCDQ!wrn!#4K[z!#4Kf8hO2SCI!#4K%J!#4K~SC!tm%!#4K'B!#4K+A!#4K&L!#4KUDQB2QC@Q?xQCB!#4K$BO<SCMg03L:SCN!$%>FH!#kU%FQ2;O5!$%;$CO!$%;X!$%%%EO<SCP!$%;-HO2SCQ!$%;-!#}3,EO1O1SCR!$%;1CR!$%;BFO!$Aj$C!1B-7!s~$3SCT!$%8H!ss%2!sZ%U!$%5/C!1B4K4J!$%55C!#7b&!$%23fFQCN!wb>!0q4%4!0q41G!$Qb+O3SCW!wsYF!wa%DO<SCX!ws/GO2SCY!ws&!#RZ%!w:+D!w8%Z!ws3Z!ws41GfHQ2LO2SC[Q1NQCRO1SC\!wq/!sI%OO2!wx&D!wD%]!sH3Q!sH$!x#:!0p8,SC^!sa3TO2SC_Q!tF%!s>-VO2Q2XO3SC`!xF?n!xF&!0pZ5SCa!xF3!#tk5D!#=h8F!#cW&Cb!#=#$c!#=n8F!#WL&CdO2SCeO3SCf!#=w8F!#Jw&CgO2SChO3SCi!#=}8F!#=}'jO2SCkO3SCl!#u48F!#=x'mO2SCnO3SCoQ;5!zk5!2ZI%4!2ZI1FQ2BQCo!zl+p!zlYEQCo!zI$O<SCq!zm%!s9&FO2SCr!zn&Fp+04!-Z?+4C!zn%sO3SCt!zq1s!zq&SCu!yL0G!zt&v!zt$ZO1SCw!zt2G!zt/!$Xx$Cx!sH3!zt@D!zt/y!sa3!zt$zQ!tF%!s>-!zt,!$5i%O2SC|!zT%SC}!zz01GfH!$@H,!2Z+5SC~O2SD0O2SD1O2SD2O2f6Q;5QCqQD2f0!s1$rQD1Q;5!-tD$QCo!'<o%Cb!2%9$!s=,~!s=$dO5SD3!s@0!&8w$CgO5SD4!s@1_!s@$jO5SD!t0-!%En$CmO5SD6O2SD7O2SD8O2g03LTSD9!sN$l!tX+Q9<QCnQ!s>&i!s>,?_QCk!s>'f!s>-GQCh!s>'c!s>,>~QCeg03McSD!{3&!'%v%!sE$!#FZ4!%1:$2SD;O1SD<!#FZ+D;!s>%=!#u:~!#u:HGQ7eQ!'In'!#AfN!|6$BRQBRO3!#ASzD!sM%AQD<Q!vLh>OQ>Q!'idK!/sk$Ep+02I!'IE,D?!uWk!uT%SD@!uWmSQ>T!'e/G!uS1!'e/&DA!uRqQ1[Q>!%^8$SDBeSDCO8QD@QDC!uil?7Q?9Q!w[uD!#Lq2Bc!%Mp%012USDE!u8m;Q?<Q!wAw?=!wA&FeSDG!#K&&eO2SDH!#K,&dO2SDIO6!ue0!,xy$>\Q>~O2SDJ!uv&>;!#@_'USDK!uxl!#4tC!-&~V!$'G$!&y-'!#wHF!#5`'!#5bO!vK%BSQBeO2!s1$fQBR!#De%!#5oxL!xR&6aQ!wc%?=!wc&SDMeQDHQDIO6O=!|zsOQ?Q!|zvN!|z4t!|z0O!u8mSQ?T!|zyU!|z&PeSDQ!|z'hO2SDR!|z'gO2SDSO6SDT!|}9?GO2SDU!uy&!|}1V!|}~!|}mL!|}IR!|}gv!|}&w!|}~!|}$!,[]$!|}%U!x[&!|}'XeQDRQDS!|}wgQ?i!|}vY!|}3C6!|}0Z!u8mkQ?l!|}y!/;`$SD[eSD\!|}'!s8$]!|}'jO2SD^O6SD_!|}:_O2SD`!uy&!|}1a!|}~!|}md!|}Ij!|}fC8!|}%C9!|}~!|}$!$7R&6aQ!wc%?m!|}+ceQD]QD^!|}v=iQ=k!|}vd!|}4G!|}0e!|}m{Q?|!|}y}!|}&feSDg!|}'nO2SDh!|}'mO2SDiO6SDj!|}99<O2SDk!uy&!|}1l!|}~!|}l!+=c'!#nEF!|}c!28u%CJ!|}~!|}$m!xU&6aQ!wc%?}!|}+neQDhQDi!|}$;5QD3QD8Q!#Y\+!#Zw%!#Y\3!s>'!#Y\2!s>+!#Y\$:QCc!''[&!s>$!xs~!xs1!x/A4Q7e!#JY-!#XfReQBe!#Xf}!%w=$AQDDQDGO8!s-%QDNQ!#E-7?=!#E-%pQ!#E-%~!}0/q!}0~!}0f!#NX$!#E-O!x#+!}0Wf!#E-/e!}0~SD!/n0%!}0$!wc$?U!wc&SDs!#E-/!xO%YQ!#@X7?=!#@X%tQ!#@X%!xO0u!xO~!xOm!#@XN!xOb!#@X-!xO~@SDv!xO-!wc$?m!xO+w!#@X/!xO%dQ!#<&7?=!#<&%x!#<&&!xO0y!xO~!xOl!#<&O!xOc!#<&,!xO~@SDz!xO-x!#<&&!xO&{!#<&24QD7!#<&+!#oa&!#<&2!s>+!#<&%:QCf!&r$&!s>$!#;j~!#;jMLQ7e!#7>-!#;jRvQBv!#;j}|!w`&DNQDQO8!s-%!#6A<U!#6A%}!#6A%?G!|p/~!|p~!|pg!#OsT!x#+!|pWw!#6A/v!|p~SE!&@2$!|p%}!#6A%!wc%SE1!#6A/!xO%!#6A:U!#6A$E!u,%G!xO1E3!xO~!xOl!#6AP!xOb!#6A,!xO~@SE4!xO,!wc%?}!xO+5!#6A25QD6!#6A,!#~b%!#6A&:QCi!&Zd&!s>$!#6%~!#6%MdQ7e!}U/!#6%QC8QC8!#6%|E!tT%AQDYQD\O8!s-%!|X=m!|X&7!|X'_!|X/8!|X~!|Xgj!|XUd!|X]C9!|X/C8!|X~SE!sk%!|X%7!|X'!$82$E:!|X/D:QCl!&Dq&jQCm!|7~!|7O=gQ7e!wc/!|7SIQCI!|7~!s_%A!|%$g!&AB$O4O4QCreSE<Q;5QCtQD0Q!-@|,f!$<U$SE=Q1PO3SE>!$77/!$<H$SE?Q1NQCsO1O3SE@!sI3cO2SEA!$8b%B!sK%B!sH0]O2SECQ1NQ1WQ1XQ1IQ@G!$8T$SEDO3SEEO2SEFO2g03O@SEGQ1=QE!%>p0F!%>pTB!s1,A!sK&Cs!%DE?C!%DELEHg03O^SEIQ@W!$W+&1Q1PfBQ2_O1SEJQ5p!u{$PO2SEKO6QE>Q!%;2$1P!s+$FQ1=f0!wB$!yG$LSELQEK!$;;%_O2f0O6SEMi2^1!#df$^Q;5QE@QEFQ!vD&?!vD&EHQ!tY&a!tY'NQ!-[o$Cs!w1%NfBQ2aO1SEO!ti&ENO2!-Iw%!sq$ENO3!tq'!sd+ZO2SEPO1!u%/C\!u%'g03PcSE!0Cz$!s]$1NQEPQCZ!+Cf&=!$E7%1NO2SER!t-$!$G`$!-S]+CR!sv&4!$9c5!$>r%SESO1SETQ!$9c'ES!s>%U!~{f!-|$3QO1O1SEV!-|$sEPQ!-`<$CZQETQEUQ!-]@&!s5&!uC%:bQ:dQ:eQ!-[f`Q:lQ!-Vc&!uR+S!uR%WQ1kO2QEWf`p+04I!-Vo~O4O6O8!{A&aO2SEXf0O!#69$!{<%BQEE!{<'A!{<4c!{<+!#3n%fBQ2cO1SEY!|v'!#40'2SEZO6QEB!{2+!~;&!}+0!$N9+!{0%!sm0C!~f$!t|%c!}?'[!t|&!ts&C!ts4]!}1,!'<,$@!+hU$E\fBQ2]O1SE]!}1'\O2SE^!}4,CQE\O3SE!+jJ$=QE\!t|/ED!#3&+`!si'DO2SEa!tt&]!tt'!#tP$^!#8M&teQ;5QC}QC~QCug03Q@SEcQC|!z+0!yx^!&VX+!#<I3\Q!+CM,!%?j'm!/qD/EdO!,Z`D!/LNV!,MH$4O2SEe!,Nm0EfO6!&dYBEf!sHC!'=A\Ee!#?'&:g!+A#-!,M[84O6SEg!&eJK!&[63:mQ!/NP&SEhQ9!+s;+f2O2SE!/9y$!/Nr2!$ed0!&Zf%SEjf0Q95Q1^QEV!#3D%Vf=f^p+04G!~,&!#6%kO2i2_2Hc!uH$_!$OL$f@f1g03Q_SEkf1Q!5m3%!5n=&!5n#'!5mi/e!#=Y'2gQ6Jf0O5O2i2`2Hr!t%$`!s+$0SEl!&Yv0i2a4HDI!#8O$ai2b4HDI!#UJ$!|s%a!s25i2c3Hm!%&]$c!s+$Ki2d4__r!s4%d!t:$ci2e4Hinv!s4$e!+Q=$n211100001012!s/$0!%YE$Ki2f3Hf!t{%f!sSEg2H!&k$$g!sRC!s+$!0Y=%n20!sL-123000i2h1e!u-$hi2i4Hsok!s4$ii2j3Hf!up%ji2k3Hv!s3%ki2l5Hpin!uy%li2m4Hsc!vb%mi2n4Hsc!vb%ni2o2T!#N[$of0O1Q2IQ84O1!-h$,!/^U'!-`~'cQ!/]q$1\!/]q$EmQ8iO2SEnQ!-ac2!/\,,2h!/\,3Eo!sE'k!sv&5jQ@AO4SEpQ!/\G+EqO3SErO3SEsO3SEtO3SEuO3SEvQ!/V-1EuQ!/UY-EnQEtQ!/UY1!/U2'd!#QO'4SEw!sM'!#FC&!sS-Q1X!0JQ$!sS'x!/Ubp!&g=8!,lG8!w/$yQ9D!+Ur9EyQ!/T_7SEz!#8d1!/TCM<d!,`^/E{!}T%SE|!#9-Y<jO6SE}!#8/CT!#8QY9V!+T_$E~!sgC!+T@D!#9\\<!-uL'F0Q<oO7SF1!t<D!/Q4C!/P#D!/NmH!-KH'!&yG$SF2!'']g!,_nQ!#KF$!5Q?$!#;l'!#Xm%!%Q[$2f4O2SF3f4!%VQ$!s@%f1!/Nf$F4QF!&+:'Eif!1AU%!#<L$8O2SF5f:O2SF6Q1ZQF5f<O2SF!,a-$\f!,0k'f8!%WY$9!/Ns-7!/Ns-8f9O2SF8!',S,F8f7!#ZQ%!#=O4!s+;!#Vz'!s+$!&qmA!s+$YSF9f0Q:x!/O1+Q9v!$\?0!#4f'f=!/O6/+03f!+Tn2!#=r$!#Mel6dQ6fO6!+TR'6aQ!/Nb$!/NW'!/|r$O2SF:!-u12EnO4SF;!-zj-pQEsQ!/9Q1ErQ!-zT':UQ:[Q:]Q!/0A'!/,61!#Nwi!zu+!zx3!+f%4!+ee5!#6l1<W!#HM+^f4Q!-K_$!#6=B!#3k@cQ6E!#FI,!#3>A!'-_f!#6ND!#6+9;{!uBAEeQ!/+U-!uD-!/+Z$!'-oji2p4__p!/\=$pSF<!xS<:V!,2^,C!,ls%f;Q1^f5!-8f$F=!#3r':of5O2QF=!~kF!~_=!~S0!s+$pSF>!-5D-0O2Q:q!$eT6+040Q:IfEp!3|D&gp+0!1M<$iO=!~Qj!/-F8F?O6Q:ueQ!/,j/EoQEqQ!/,B-2IQ:wO!&]G$4!s@4m!s@+!/,a~!/,aG3!{LC!-oZ-3!#O}K!t^%Eh!/,a$Q9!#OXAQ!/,N~!wz$2IQ:z!/w14EoO4!x7/!#H['!#GJ525Q!/MT-:KQ!/MG'fQ!4=-%5jO4Q!/K;+Q!/K6%;?O3!#Gz%!%7T&4SF@Q!/_x,!t8+5jQ8;Q8;fB!yN';Q!#>|&Q:M!/_o+SFA!/JY~!/JY0!#5%?<ZQ7eQ!-15'!#nmS1m!%kf%FBQFB!#nv0f0QAZ!#j^+O!/}eqSFCQ6^!w&$!/`L,>[O2SFDO2SFEO2SFFQ9zQ8;QFE!/aK0;O2SFGQ1!sg$!sQ%HO2SFIQ1ZQ!s?+!t$/2^O2SFJO2SFKO2SFLO2SFMQ:1QFGQFH!s+$LQ:2!s/$G!/aG%FGO2!/aG?:4!yJ%!#i}%8;O2QFEQFKQ!/`v^!/`1':9QFDQFJ!/_~_!/_M->[!w+$f!/^D&SFN!{1l!/GY$!w%%O!/GI+FJO2!#G1$QF!-]z1SFP!/G>/FJ!/G>3FQ!/G>/!sh0!sF$R!#R>MEy!,%#?!,Mm';rO3!#R>6FS!}X+!-3,D!#PE<<lO7SF!#Q-C!+~HD!#PgD!-/_,!sH;Y!sHC!#P_,!,$J:[!#4UC6E!'TK-SFU!#BP+!#Oq~!#Oq3ZQ:E!zL$m!+|r$!-]f$FVO2Q>tQ>uQ1[Q<]f6O2SF!0]i$\f5O2SFXQ!-0n$!#Bo+1\Q1m!/vg%FY!{K%FY!'UBJ!#C/B!#Nh=Zf0!#C$8Q4nQ:IQAT!#7]+p+01N!#C6+fCp+03!#C=$O?!#7xi!#rg8!/d0$!#Nw&!#=Z=!/c{&:O!#O'$!#=c;!/as$@AO2!#=k-SF[!#?C3pO4SF\eQ!/EX0O6Q!/EU9EvO3O4SF]eQF]Q!/EP$!/E@'E!#bI&!#b&+!/EI3EnQ!/E'%F^!#hT$SF_!/E,5F_O4SF`eQF`Q!/=R';MQ;fQ!/+\-!-jZ-!-cp-!-]/-!-V4-!-O97!-DFu!#6dG<bQ;s!-Ct4Fa!#6;M!-@6D!-?oD<!#5te!#5G9F0!#q~:;O6SFb!#Pj,!-?%d!#5>;B012p!wbB1Zf6QFVO2Q9!3Ss$]f:O2QF!%M-$]f=O2Q!->Ox!s+$pSFcf0Q<S!->XKp!->V2!#Pl$!#4Zj!#4N'!->[4!-9[%Q!-6|%!-4n&Q!-2N?Em!-2N$FdO4SFe!sP$!-1l$!-12$!-0H$!-/f$[Q!-3>?6IO4SFfO4SFg!-/^$FhO2SFiO2SFjO2SFkO2SFlO2SFmO2Q!,uV$FeQFm!#MK5!#;0$=y!#Ld&Q!-w&$!,ucl!-b8$Q!,s2rQ>5O4!#9,'!#<X,Q>6!#`s%Q>8O2!,nT&Em!,nT5Fd!'Sq<FdO3SFn!'Sq'Fn!'Sq4Fe!,nT&FlQ!,5p'FkQ!+g]'FjQ!+AJ'FiQ!'s7'FhQ@6!w^$g!'sC,x!wO$!uD&!0Su$2SFoQ!'Vi66cO1SFp!':M$6IO3SFq!'s;lQ!#WTX!#FJ<J!,BkD=zQ>2O!/pPG!zt%<L!vK%=}Q>3!#Ig/!0P1-!,v2$!0P4r;5QFoQFq!'oq~!'oqL6FQ9QQ9!'oqCFo!'oq~!09k$!,}[~!,}[r!&JY$h!,Z9&|O2SFrO3SFsQ!'nd0!#_;FSFt!u$&!,}t&Q=|!s{$!'n$0!#_<'SFuQ!,}`rQ5gQ!,_?-d!#s]%!1I<&!uY$v!,_?4Q!,_:5>X!055%:=!,_&~!,_&N!,^r$Fr!{ODv!{OsO4Q1!'qH&6c!'qH16cQ9wO2SFwO2O2fV!'qE-6c!'qE$Fx!'pc%F!sP$!#87%!s<+!sl%1!-R1%SFzQ:1QFxQFy!sJ4!#ZU,|O1SF{O2SF|!'qU$Fx!'qUKFwQF|!'qUb6c!~U$pQ1DQ6cO2Q9wQF{Q:>!'qU,Fz!'qUj!tm&!#d6=!#:8P!~|AhQ!,VJ/!#uX@bQ6EQFs!#s<4!$';Wc!tI0SF}!tLG9S!$%},!#fcN!'ql%f0!#d,%~!$$k$^f1Q1mQF~!zU+!sQ%!&XO%G0!'r6$F4!#Wp/!#g@->y!#~L,O!-zBq!s+$!'qn;>9!|m$!#As8>7!'q^'1U!'tA$!'q^>8e!'q^5Ff!#Dk=fO3SG1!#Dk'G1!#Dk5ge!#J{3O4Q!'qX3!'qM-FdQ!'qMP!s\%fQ!'qN2O3SG2O4SG3eSG4QG3Q!'qK+Q!'qFI2hQ!'qF+G5!s}'6Q!'pY'G2p+03lQ!'o&;Q!'n}%CO1SG7Q!'i['!'n}-^Q2WO1SG8!s7&!'nV'!'nN'!'nF'!'n>'!'n6'!'n-=!'l]'@!'lf'o!s8'!'m~&!'mv'!'mn'!'mf'!'m^+oQ!'k36!s$7SG9Q!'ik+!0uW'!$?+&Q@ZO3SG:Q@[Q!'_I4EmQ!'_IP!'`#'!'_R2O3SG;!s,%<!t^$!'_I,!$A8$4Q@aO3SG=QG;!sH$!'^xB1\O4!#_v$@AO4Q@!{f$>O9SG?QF_Q5pQ!'^^3!s@$O4SG@O!'^^%Q!'^Y1!ya%!'^T-@mQG2O5SGA!$B3'8QG@!'^I$Q!'Z_<Q@vQ@wQ@xQG?O1SGB!'Xc7Q@zQ@{QGBO!'XO'GCQ!'X/3Q!'X&0G?!'#n+!'Wh6QA2!tD&D!&x~&!'W^%QA5!s@&EO!'WYHA7Q!u20GCQ!'UPB!tm/!'U67!te,!'U6&!t]:!'1K>!'Tt0D!'Tt&GFO3SGGQ1!'TtY!12>%!2i1+3!2i1%A?QA!4a%&<Q!'Q~DAH!vW5I!vW<n!sV$?!'P2A!vW-!'P2%!vW4!tL'JQGB!'Ng,GCQ!'NPB!tL/!'N67!tL-!'N6%!tL2!wu@MQ!wa%H!waX43!wa'4!2dc+41!wa&QQAQ!wa,!'K2=A[QGB!'II,GCQ!'I5?A]!v50!'GO7!v5-!'GO%!v53!t:,!'G2>A_!t:0!'EM7!t:-!'EM%!t:0!wG@a!wG&I!wGY7!wG+!2_p+4!2_p%AeQAe!wG,!'B@=GCQ!'A{?An!u{0!'@=7!u{-!'@=%!u{1!'@=0Ao!sx0!'>X7!sx-!'>X%!sx-!vs@q!vs&J!vsY;!vs+!2YW+49!vs&uQAu!vs,!';KEA}!ua0!'9Y4A~!ua/!'7s%!ua0!s`$!'7Y3CO1SGKQB2QB4QFpQB3Q5d!-QR$GL!sd+SGM!'5WDB6QG!4<?$GN!'47-G:!tT4!'3u-!tL&8QFpQ!tA-!y`%ef0O1QGM!'1o/DQGK!'1o&CO!'1o1D!'1o'GKO!'1o/GO!$iH%!'1o%C!'1o,C!'1o$GKO3SGP!$i_%GKQ!'1o'!'1U5=!u$4!'/R&Df0O6!s_'!'/5/!&P/$@!s`3!wt$BBQBWQBYQBhQBiQByQBzQC;QC<QCLQCMf0Q!&6#$!7N>D!&:V5E!&:V8G!&Q@CG!&Q@CG!'0CCG!'0CCG!'0C-GQp+04D!7PPVp+04FQGQ!2LP$4DO!2LP%!s0%2!s0'!$wf+!7GB/!sO+!7?~8!sE+!79F5!t$+!7Pi3!'KEH!5fv%4!5fv%G!3Vk&!#4#SI!#4#'!5e{+4!5e{14GO1O1SGRQGR!#46'1!&D`+!5ep04FQG!&IC2G!&ICCH!t1%SO1SGTO!&IF6!5esL4!5es:!t$$!&I@H!5esR!|tXG!|t9I!|tDI!|tDI!|tDI!|tDI!|t-!xG$!|q[I!ur6H!ur9J!urDJ!urDJ!urDJ!urDJ!#3h/U!#3#%G!#3#'G!#3#'G!#3#'G!#3#6G!#3#@G!#3#=GO!7\jg!uE%!wH5I!wH9K!wHDK!wHDK!wHDK!wHDK!wH-!wE&!5lb'4!5lb'4!5lb'!~T$?SGV!wH3H!wHAH!wH>!7PO3O2SGW!#7JI!5mn%4L!#7JbM!#7J'!5ls+4!5ls14K!#6?$XQG!'pz%!#7J0!5lh04JQGX!#7J2X!#7JBL!t1%YO1SGZ!#7J7!5lkL4!5lk:!t$$!#7JHP!#7JR!|ETL!|E6K!|E9M!|EDM!|EDM!|EDM!|EDM!|E5J!|E+J!|E+J!|E+J!4/2/!ug6L!ug9N!ugDN!ugDN!ugDN!ugDN!#7P/[!3~7G!zg$!3~7/!s8%!3o%,QG!3yz>!sg11!sg<!3bw;!sg12!sg3N!sg&!$9A+!zc$!2K\&!sR$!3W^+QG!3yX-!sC$!3MI%!s@6!|}$!3;1S4M!t]$!sl+!3BP14K!yz+K!yz+K!yz+KO!3~'5!#7J-L!#7J@L!#7J=LO!7o]Vp+04!5t%%4P!#7GbQ!#7G'!5s-+4!5s-14O!#6<$\QG!$q~%!#7G0!5r{04NQG!2}M2G\!#7GBP!t1%]O1SG!2}P74!5r~L4!5r~:G!2}PK4!5r~W!#46;N!#468P!#46CP!#46CP!#46CP!#46CP!#6w-!#43GM!#433M!#3J2!u|5O!u|9Q!u|DQ!u|DQ!u|DQ!u|DQ!#74/_!#6A>N!#6A3N!#6A3!3{]>!sg12!sg3!#6A$!3{[;!sR$!#6A-!3{=-!sC$!#6A'!s@4!#6AYP!t]$!sl+!#6A2N!#6A'N!#6A'N!#6A'NO!45F:!y;6P!y;9R!y;DR!y;DR!y;DR!y;DR!y;0`!y;?O!y;4!s8$O7SGa!y>-`!y>?O!y>4O!y>4`!y><O!y>2`!x|/O!y>/!s@4!y>ZQ!t]$!sl+!y>3O!y>+O!y>+O!y>+O!y>1SGbQ!#<Z1P!#<Z@P!#<Z=P!#<Z[!6#p%4T!#<ZbU!#<Z'!5~u+4!5~u%EWQEW!up&!#<K/!5~[04RQEW!#<K1EW!#<KBT!#<K$cO1SG!6M674!5~^L4!5~^:G!6M6K4X!#<KoR!#388T!#38CT!#38CT!#38CT!#38CT!#<K/!#35<Q!#353Q!#<ADS!ur9U!urDU!urDU!urDU!urDU!#6+/e!#5@>R!#5@3R!#5@3!3{S;!sR$!#5@-e!#4~-R!#5@-!s@4!#5@YT!t]$!sl+!#5@2R!#5@'R!#5@'R!#5@'RO!4;U8!xP6T!xP9V!xPDV!xPDV!xPDV!xPDV!xP0f!xP?S!xP4S!#;V&g!xS-f!xS<S!xS2!4$b-!sC$!xS+!s@4!xSZU!t]$!sl+!xS3S!xS+S!xS+S!xS+S!xS/SG!+D0'!#:k&T!#:k@T!#:k=T!#:k[!62m%4X!#:kbY!#:k'!61r+4!61r14W!#9o$iQGi!v#&!#:z/!61g04VQGi!#:z1Gi!#:zBX!t1%jO1SGk!#:z7!61jL4!61j:!t$$!#:zH\!#:zoV!~\9X!~\DX!~\DX!~\DX!~\DX!#:z/!~Y=U!~Y4U!#8'2!ur5W!ur9Y!urDY!urDY!urDY!urDY!#5P/l!#4d;!4h@0QGl!#4J-!4h>,!s@6!#4dYXQGl!sl-!#4d2!4h:'4!4h:'4!4h:'4!4h:/!we?X!we9Z!weDZ!weDZ!weDZ!weDZ!we0m!we<WO1O6SGn!wh-!4#N-!sF$!wh+!s@4!whZYQGm!sl-!wh3!6<f'4!6<f'4!6<f'!sX$!wh&SGoQ!#9L1X!#9L@X!#9L=X!#9L[^!#9L%\!#9Lb]!#9L'[!#9L+[!#9L1!2sb$GpQGp!xP&!#9L/^!#9L0ZQGp!#9L2p!#9LB!2mT$GqO1SGr!#9L7[!#9LL\!#9L:r!#9LK`!#9LX!}q:Z!}q9\!}qD\!}qD\!}qD\!}qD\!#9L-!}n;!4lh0!u[6[!u[9]!u[D]!u[D]!u[D]!u[D]!#4N/s!#3_-!4ja,Q!s@5!#3yY\QGs!sl-!#3y2!4j]'4!4j]'4!4j]'4!4j],!#3v2[!#3v@[!#3v=[!#3v4g03RkSG!35iap+04^!y%6]!y%9_!y%D_!y%D_!y%D_!y%D_!y%0u!w|%!#5\'\O!3BN%Gv!$]Y%1\fIg03T=SGwQ1rQGu!|<<!sc%f2!&6Z5!#5A%xO2SGyO1SG!3^|&3zQGyO1O2SG{!%,hj!/z132J!$horQGzQ!u#g!${N~!${N$S!${5VG|!${5/F4!${,:G}!/y|3!w3v!%pt%!t2&g03UN!/yX&G~eO:Q5p!3GU-!#;R&Q5pQ6:!v8%GxO2!w{n!%@UH`!s+$aQ9CO3Q9G!%kDB!%{8%If2Q>k!/Qg=<e!%{/-!%khF!%if:vQ9Z!/P>[;xQ;{!/N^a!%\m$!%'3%\Q9O!2H]+H0!t$+H0!%A4pSH1!%OF>FX!0g:&FX!%wQ$!#9F$mf2f3O2Q<]!#9Z+mf3f4O2Q<t!#Ao,!s+/!%A-OSH2!/L27Q43Q!6ZH'+04!631$H3Q!5|=34!63b'!}A$p+!4{{%n!0g[r!uw+!tR0Gv!tK%Q3~!s2$SH4!6,}%e!}4kQ!#6-W9V!$}L+!1Z^CSH5Q1DQ:E!1ZK1SH6f0QH3p+02jO!%9-r!#;W$H4O2!vJm!%0`_!&+N$!3eME}!%0`lSH!s|%A!uy~!uyN!#4H$6FQFr!/\-$9R!v+C!#:K$!2I~%Q4f!2,CoH!2>&$AOK!#RVU^QB2QGu!$^,+E!#D+$GvO2O<Q!3Uzl6uQ6vQ!3U364!3@_$H9O2SH:O1SH;!#D7+H:O1O2SH<Q!3OD079Q7:Q7;QH;QH<Q!3KY-Q7>Q!'|wH!6]I%4!6]I$SH=!#V?]b!#V?'!6\Q+4!6\Q14!3F>$H>QH!5Ph%!#V?0cO2SH?!#VB-_QH!5P]2H>!#VBB!3BL$H@O1SH!,K#74!6\LL4!6Wb+H!8=n0UQH!,JyLef!x4$C!#VHHfa!'};@!3Mw%4!3Mw$SHD!$f?'b!$z++!x7[a!x7+!3Lg+4_!x72!3Nh$HEQHE!x77!3Lh+bp!|s$H!3Lh2H!3Lh41GfcQ2LO2SHFQ1NQH>O1SHG!w;/!sI%OO2SHH!x9&_O1O3SHI!sK3QO2SHJ!xF=!3LT%SHKO1SHLO3SHM!sj3TO2SHNQ!tR%!s>-VO2SHO!'um$HP!xn>1Gfd!'ug,!3M,5SHQ!xt3!#SF1!#SI%_!#SI8a!#SI%SHRO2O3SHS!#SO8a!#SO%SH!uK$UO3SHV!#SX8a!#SX%SHWO2SH!u[$Y!#Sa8a!#Sa%SHZO2SH[O3SH\!#Sj8a!#Sj%SH]O2SH^O3SH_!#6u&SH`Q!'}w6a!{O&_!#ce$!{L'aQ2DQH`!{M``!sg$!{N$^!{N,^!{N2!399$HaQHaO2SHbO2SHcO2SHdO<SHe!{Z%QH`!t{$O2SHf!{^&ap+04]QHaO3SHg!{a1a!{a&SHh!z00b!{d&i!{d$EO1SHjO3SHk!sL3!{g$l!{g&^!{g%m!sK3!{g$n!{g=_!{g'oO1SHpO3SHq!sj3!yB$rQ!tU%s!sA0!{j$t!{j&uO2SHvO2SHwO2SHx!{s'SHy!{v3c!{v-c!{v7zO2SH{O2SH|O2SH}O2fQQ;5QHeQH}g03VWSH~!x\n\O2SI0O2QHdf1QEQg03WfSI1Q!7^j&!sM$!s0,I0QHcQ5pQ!sI$!~S'!sE'O2Q!&kW$I1!t60O1SI2QI2Q1\QHb!$xj%I!4@I%QI2O!#[h6!5Gt%SI3O1SI4!#>T+I!0/9$I5!#JY~!#G3G7e!1m/,!+RZ+!%]&E!#MA$\!+t<$0!xv&!%\z%!}5'k!vW%6!&lwrO8O8O?!yl$fQH|Q!+,B'H`!+&Y%HR!+,B-H`!'PY%HTO5SI7!s@0!'</$HWO5SI8!s@1_!s@$ZO5SI9!s=,!&|L$H]O5SI:O2SI;O2SI<O2!'-@%H_!tS+Q6cQGL!s>'\!s>,9<QH^!s>'Y!s>,?_QH[!s>'V!s>-GQHX!s>'S!s>,>~QHUQ!+,P$_!+,P+HRQI4QI5Q!+%b'!s5%!z,e!+%bQLp!5Hd&d!+%b,I=!x~qSI>!uWm!+%bL!uS0!+%b&I!%qKqQDBeSI@O8QI>QI@!u^l!+%W$!wPu!+OJ,DE!t|m;Q?<Q!vzuFeSIB!'c>%HUO2SIC!'c>%HTO2SID!+%8-DK!|d'!'|W&DMeQICQIDO6O=!wgsOQ?Q!wgvE!uG-O!t|mSQ?T!wgvPeSIF!wg'XO2SIG!wg'WO2SIHO6SII!uI-V!wj'!'wD&DXeQIGQIH!wjwgQ?i!wjvJ!uG-Z!t|mkQ?l!wjv[eSIK!wj'[O2SIL!wj'ZO2SIMO6SI!+'S,Da!wj'!'r1&DceQILQIM!wjv!'qv$!wjuO!uG-e!wjm{Q?|!wjvfeSIP!wj'^O2SIQ!wj']O2SIRO6SIS!uI-l!wj'!'lv&DneQIQQIR!wjw{Q!0v552L!#vurSI!'j$'dQ!+ba'6c!+ba+IU!'w'-IV!uYlFtQFu!#yP4L!#yPvFw!#y@$IWe!xa&GLO2SIX!xa$!%Gd%IYO6SIZ!v-0!'w:'6cO2SI[Q1[QIU!'w:0I\!v2k!&;EM!&vC%jO2SI]!&K6<I]!0q},CO!&K67I^!#M?'!&u]E!3B`[>mQ9OO!-bwO!#y%'R!s^%>!1xT+SI_!#z3B!&w<E!&ug[!u8,9ZO7SI`!t9C!&M[D!&vPD!-{$D!u0@!2@}%!3G~'Ia!#v,+!'~%[!wj+6FO3SIb!xGNIbQFrO3SIcQ!'~E0O8O8SId!&Nx~!&Nx:!&wU'>rf3O2!-hL$[!,O0$4fO2Q>rO2O2SIe!#UG$f!6P=$!'5++IfQ<\QF6QF7Q!0L`$>wf9O2SIg!&xZ,mQ1Wf7f8O2SIh!,K:$Ii!-s\$1mf9!%w-$I!0c\&mQIj!&'A$IkQIi!#er+!s+J!&OeVI!1wt%I6!'6Y$!&wW+I6p,1K!$8/-!#Oh%f=fx!#Ol/4a!&wW3SIm!#8+q6aQ!#7=$Fw!+&l&IneQIXQIY!'^M&I7QI<!#W3,!#XI%!#W33!s>'!#W32!s>'!#W32!s>+!#W3$:QHS!+'++HT!#>o&!+#m&IAQIBO8!s-%QIEQ!#Hv/q!sU'!'{4&Ds!#Hv/!s[%JQ!#Dg/u!s['!'v@&Dw!#Dg/!s[%OQ!#@X/y!s['!'qL&D{!#@X/!s[%TQ!#;R7?=!#;R%o!#;R&!'vb-Ip!#;R~!#;R&!#:PO!#8wf!#8-~!#8-N!#7Ya!'yX$!#7KI!#7=$!'yX,!#7=$q!#7=~!#7=:IeQ!#6W1!#6M1Ih!,N5$Ir!#6D$!#6:&IkQIr!#6/~!#6/+sQ!#52wo!#52&!'{t$It!#5228QI;!#52+!#f;&!#522!s>+!#521!s>+!#52%:QHV!'|4+HW!#31&!'xu&IEQIFO8!s-%!#4=3~!sU&!'t<'E1!#4=/!s[%!#4=0E3!s['!'oH&E5!#4=/!s[%!#4=:U!#4=%u!#4=%!'t^/Iv!#4=~!#4=~!#4=~!#4=~!#4=OR!#4=TL!#4=1w!#4=~!#4=_QO2SIx!#4=4x!#4=~!#4=+y!#4=xu!#4=%!'yp%Iz!#4=29QI:!#4=,!#s8%!#4=3!s>'!#4=%:QHY!'z0+H!#`q&!'vq'IJQIKO8!s-%!#3H38!sU'!ub%AQE:!#3H/!s[%!#3H:m!#3H%{!#3H&_!#3H-|!#3H~!#3H~!#3H~!#3H~!#3HOj!#3HTd!#3H1}!#3H~!#3H_UO2SI~!#3H4~!#3H~!#3H'J0!#3Hx{!#3H&!$6~$J1!#3H-!#3?'!$#:&!#3?&:QH\!'|x+H]!~P'!t^%A!~q$PO8!s-%!~J=}!~J%J!vj%!+4Z$!~J+J3!~J~!~J~!~J~!~J~!~JTz!~JT!+%X'!~J&J4!~J~!~J`8hO2SJ5!~J4J5!~J~!~J-6!~Jx!|u%Fw!|u&SJ7!~J-!&Qi'HfeQ;5QHgQH{Q!++A-!$C&$SJ8!++A$J9!$<}/!$Bu$SJ:Q1NQH!3SY$J;!sI3!~L$<!$>Y%]!sK%=!sH0]O2SJ>QEDO3SJ?O2SJ@O2!'vV%J!&:H&!++#$a!++#T]!s1,\!sK&H!4K\'!$?n7!$;'%Q!++#EJAQEIQG9!$rs&1Q1Pf]Q2_O1QEKO6QJ9Q!+'l'!+'V'b!vu&B!'{;0J;QJ@!un':!un&!t0,a!t0'!+&k&HaO2O1SJCf]Q2a!1G&%=QJC!+'N,J:QJC!+'N4HEO2SJDO!'{K/HG!&6O&Q!+'I1JDQHEQ!+'5'HE!sD$F!+'5$H>O!+'5<!$CZ&JEO1SJFQ!$>o'JE!s>%G!#twe!+'53!7iq$!+'2rJD!'[,%HEQJFQJG!+'2+!s5%!u@%!+'2jF<Q!'Sx0lO!'AW$!u\'!-zU$JH!#gF,!$8%0+04lQJHp!9#W%2Op!6Rt%4dp+04e!'T:~!+'i+b!#3,%I!{T2=QJ?!{T'<!{T4c!{T+!#3>%f]Q2c!{K+!#3U+2SJJO6QJ=Q!+'f-^O!+'f5_O!+'f'SJK!sp0^!sp%L!u#&cO2SJM!u#-!tv&>!tv4!+'l&E\f]Q2]O1Q!+'N,J>QE\!}4+E\QE`Q!+'&$b!#5M%N!t2,!#73&g!#73$yQHzQHh!s2$kQHx!tQ&!$NJ$!#5g'b!#5gT^!#5r3QHE!s/'o!#5LGO!ut'!%$U$1QHjf^Q2L!we+HjO2SJPO6QHk!ut&HG!#3r/A!wP,Q!s['GO2SJRQHF!y@1HmQHw!uu'l!wH'!tR+O!y@0^O1f^Q2OO1QJLO6QHm!y-0_!y-7`!y-/S!y-0!-9|$JTQHH!tc2qQHv!tc'n!tc4Q!v7'pf^Q2Q!v7,pO2O6QHq!v4'L!v40BO!+3F0HLO2SJUQHJ!tL2sQHu!tL'r!tL4T!w]0TO1Q!wR%s!wR,JQQJRQHN!{J4Ht!su4V!#9p+2WO1SJVf^Q2V!#9h+VO2SJW!{]+HtQJV!{]+JV!uY/2X!w1,X!&K%-JVQ2X!&K%&WO!&K%0JV!&K%'2XO!&K%/JYQHO!|T3O4i2q2_!4sO$q!$UH$f[f1Q!++V$g!++&-!sJ$!+'|%!&l:0i2r3A0!t#%ri2s4HDI!+'`$si2t3_H!'f:$ti2u3_H!uM%ui2v2Zf!s2$v!+&|Dw3_H!tP%w!sSEx3_H!'bw$x!sSEy3_H!s3%y!sSC!sF+0!sF9!vd%!sl?2!sL$!+/'8!s24c!sV-!+/$%!s+$e!+,wGf!sLH!+-kc!tl$!5eH$i!s+$j!s+$!+-p$!0@5$!#H~$!4;6$of0O1n10212L12001021112h1112!-J5$!$H/$!s~%HQ7u!zq+Ki2z2T!xF%z!/Fk$[p+03ZQ7IO2Q7KQ7MQ!51}'7PQ7QQ!50o&p!50U$V!$WQ%Hf1Q7WQ7X!5#Xk!#B9%!&f8%!t~$!#B/k!uh$!5&'-7kQ!5%cp1!'#QV!$3C@bQ!3y#/!#TdB!#Ur,f!#RSJ!u0&1[!z\%QG0Q!5/&>Q7j!we$!5-s|!wi,!5&h?!sY$!5&b/p!5&V$!5&E'p!4|J$!#9}$DQ7uQ7vf;!s<$f!4{u+7w!s8$!4{h%Q7xp!5B3$\O2!4{4'!s9+3Q2=!sF,O2!s5&^Q!4{f2p!3o8$!4{h;!4zq~!5&m${p+03!%Bu%!4zd6!4zX1!sT%!$tS/!s9$!$yc8p!3r|&Q1ZQ!4z7$!4y^1!sJ/!$xr3!4y<Fp+03!5el$SJZ!+<E?!3vW'!4ql,2hQ8qQ8tQ8uO4SJ[!s@,!4qD%u!+<=,J\!&xn'3SJ]O3SJ^O3SJ_O3SJ`O3SJa!+;v2J`Q!4jQ1J_Q!4S/1J^!+'S/J[QJ]!zJ&1mQ8:Q!5E|&Q8:!'|G$Jb!$g8$Q6k!3/+$Jc!x%22!}b%p+03bf0!vT&4Q7?!sj'!5KV%!s4'1[Q1f!4Nm$Jb!5L8$9u!sA%!5L&'7{!sR/7{!s1$!yl%1mQ=>!tv%f1Q1\Q!t_5!5EW&7}!sl%!1m44!2`6%SJdO1SJ!2W^,J!2W^$J!'=~N!#8}/!#72,!#6~Z!#62,!#71@c!$@M+7bQ76!-2iQ!#6e+!'u2$JgQ1[f1!$>i$!#3S$!#6m7!#T-'4O!5Q-$42fGO3SJ!5}6%!s+$!#6zj!5>d'1fQ7}O2QJeQJf!#;d~!#;dA!wdZ!$qI$:XQ:AO3!woY!wf0Jc!wf9Q!wL}!#;B;!sO$!#;>&6^Q:]Q6kO2g03Y?!4A<n:DQ:HQ!4CVs2!#<g$:tQ:s!4M44J[O4eSJi!#64,!#7B'f!/gX&:t!41e$Jj!se4\O4!'j~2!'j|:JaO3O4SJkeQJk!'j|2J\!s/'[Q!40_%Jl!'jX5JlO4SJmeQJm!'jX~!'jXz!#4C&!s%-!3-}9<ff2Q<8!3-I7!1z|%Jn!#Fj`!+^3$SO2SJo!+^30J!'jRD!'k`~!'k`'!$Q[E7bQJoO!3'o1J!'l@+!'k?|Q!3$y?p+041!3${~!3${J!'iF7@<Q@;!'DBL2hQ!06O'JrQ!05b3!'D/?!03~9!03q&!'CwcuQ!0-v9JsQ@Z!'BK%@_Q!/y?$@fO9SJtQJl!'@D7!s@$O4SJuO!'@D9!uv%!/wS/Ju!'@0MJtO1SJv!'@0>Jv!#LY$hO3SJw!'@0CJt!'@0D!tD%xO2!'@03!s@%yO!'@0K!u20Jw!'@0C!tm/!'@07!te,!'@0&!t]:!#O@8!/m\$!/lw$!/lk1!u[$!#Mz4k!#Mz<!6~''!/l;$!/kb1!sJ/!#Mz3!/k='Jz!#M}7!'@=0!vd4!'@=A!vd/!'@=7!vd-!'@=%!vd4!tL'JQJv!'@=,Jw!'@=C!tL/!'@=7!tL-!'@=%!tL2!x&:N!s+$O!s+$!/f40!sl$!x&5o!x&<4!8^P'!/ek$!/e71!sJ/!x&5!/dj&J{!x&:!'@^$Jv!'@^,Jw!'@^C!vV/!'@^7!vV-!'@^%!vV3!t:,!'@^A!t:/!'@^7!t:-!'@^%!t:0!wh:b!s+$c!s+$!/]l0!sj$!wh443!wh=4!wh+h!s+$j!wh64!wh:!/\A&J!'=2:!vD&!'A#A!vD/!'A#7!vD-!'A#%!vD11!'A#2!sx/!'A#7!sx-!'A#%!sx-!w<:r!s+$s!s+$!/W@0!sh$!w<57!w<=!8S<'!/Vh$!/V71!sJ/!w<5!/Um&J}!w<:!'AH0!v&/!'AH7!v&-!'AH%!v&/!/J0$B:QB;QB>Q!/B~&!'<uB!%\+8!-YX$!-Xs$!-Xg1p+0!9,R2!s9$!vb=D!vb'!-X:$!-Wd1!sJ/!vb4!-WBK!-Vd$!-V#$!-Us1p+04B!u#5B!u#4C[!t[&!:#n'!-UA$!-Td-C_!sJ0!-TL3!-S{5!-QF$!-Pg$!'A$$!-Ot1p+04AO3SJ~!tr3!7{S&SK0!tQ-v!tQ&!:#d'!-OB$!-Ne-Cz!sJ0!-NM,K!%KM%SK2QC~O2SK3O2SK4O2SK5!-Mv,K5!-Mv'K4Q!,@#$J~QK3Q;5Q!,?g-E?!t9&AO1O3SK6QEF!$9Z'!,>['!,12$Js!$7t-QEJQ!,<^&E!#U{$^Q;5Q!si$!,;~8Js!$7S-!tD&Q!,;n'!tW,2O6QK6!$$n/B!$$n6!x5$!wo$LQEZQ!,5CMJs!$0X2BO1QEYQ!,5&&!,45@Js!$/G-QE]!$/C$E_Q!,2w1J~e!v3$2QC~QK0QEcQK1!,2r~!,2r-Ed!,2b-!%%vC!,2]U9O!#SE0K7!,2RDK!%}HZ!#U&@6!%#%/!,2R0!,27TQ!,1:+p+04O!6f3$+04O!,1>&H!,1>t!tI$_Q!,0/2!sE$!$#f~!$#f~!$#fgQ2IQJZ!,-q@!,-X4!#qA-!,-X%!#qA-K8QEqO3SK9O3SK:O3SK;O3SK<O3SK=!#q<2K<!,-42K;!#pp&XQ!,,q4!,,V~!,,V+!,+_3!&0S,9K!2[<G!,+W'K>!#3$YJpO6SK!4@oD!+ZOC!,+8~!,+8DJo!#4t'@!,+8$K!0~%+!,&W|QF9f!4-K%3n!#u-$!%-P'!s:$!%Y`0!yx+!,#'4g!,#'~!,#'6F:eQ!+~U2K:!#z$2K9Q!#k+-!},$f0!~1$j!+o>4K8!+o>I!+nCMFAQFCQ!+j&1FIQFMQ!+f=mFOQFPQFQQ!+e%@!+d2,!#i=D!+ck~!+ck+J!+cke!|:/!+bz}QFZ!|<'40!|<-!#hS60!+`WIi!+`W~!+`W3F[eQ!+_ANK=O3O4SKBeQKB!+_A;K8!#;;+!+_$'KC!#sN5KCO4SKDeQKD!+_$~!+_$~!+_$4!+^Z,!|cE!#qx~!#qx+J!+^ZZK@Q!+^?~!+^?3Q!+\P$P!#r/M!+\R7j!+\R~!+\R?!+7NQ2hQ!+7;'KE!+7;Q!+739!+7'k!0}p&!+7'5!sA'!+7'Pu!+7'LK!1-Z$!+7'1rQ1jg03ZNQ8o!5'd$2!+78&KG!#sk%G<Q!+5i$G>O9SKHQKC!#sk7!s@$O4SKI!#sk:!wW%!+4u/KI!#skMKHO1SKJ!#sk>KJO!#sk'KK!#skCKH!#skD!tD%L!#sk5!s@%M!#skL!u20KK!#skC!tm/!#sk7!te,!#sk&!t]:!#eg8!+4Sx!v>$!#]m%<Q!#s>G!v74!#s>A!v7/!#s>7!v7-!#s>%!v74!tL'JQKJ!#s>,KK!#s>C!tL/!#s>7!tL-!#s>%!tL2!wU:!+4Gw!tO$!wU,!#ri@KJ!#ri,KK!#riC!v%/!#ri7!v%-!#ri%!v%3!t:,!#riA!t:/!#ri7!t:-!#ri%!t:0!w;:!+4;w!tM$!w;,!#r<=KK!#r<C!uo/!#r<7!uo-!#r<%!uo1!#r<3!sx/!#r<7!sx-!#r<%!sx-!vg:!+4/w!tK$!vg,!#qgH!uU/!#qg7!uU-!#qg%!uU0!s`$!+3@/!+4%4!$yJ$1WQAvp!0X-$!s$$!sk'SKN!+48>!+4$0KG!tK4!+4$:!tK2!$Hf';!$Hf&9!tW2!yq%!+4N$KNQGOQ!+3>O!t>;=!t>';O2SKOO2O2SKP!tD-!+3jO!t4;<!t4':!uL2Q4WQ:JQKPQ:J!t'&!t$&p!--'$:p!0;$$!&EG-A!tB'!s%/X!&H88A!&taCA!&taCA!&taCA!&}A-Fpf0!uW+i2{1l!vd${f0!v>&KOO2SKQg03[WQK!'V\$!x+5!u['!x,$KQ!wY,!z%$!}VU!0<j,O!/b\hA!s},Q>;QB[f0!0&%%!0784BP!sA'!03/1[!/r?+Z!/Wr$!uRVAQ!01D%!uPjBQBj!uS$Q>~QBlf0!/wv%!0,74Bd!sA'!0%B1l!uN,k!uN\BQ!0#9%!uNjCQB{!vN%?GQB}f0!/mF%!/{+4Bu!sA'!/w71}!uN,|!uN\CQ!/ta%!uNjDQC=!vN%?_QC?f0!/bI%!/pT4C7!sA':!uN0C?!/_:+>!uN\DQ!/id%!uNjEQCl!vN%9<QCnf0!-CI%!/eW4CH!sA'!#Vy$A!-D7'DQCqf0!uCVFQ!+AN&!1-H$!+:>VF!&Xv8H!',ACH!#7^CH!#7^CH!#7^CH!',A-K!ul$E!+:AZGQKR!'2d%E!'2d'E!'2d'EO!'2d&E!+836E!'2^@E!'2^=!<c\3O!'?XL!9MT%4!9MT%!&h?\J!#D+'!9LY+!+5S$WQGSp!/Y\$!s$$!&by/!9LA04!w[$F!$2i4F!$4j<!+C[2!&g{&!9L8L4!9L8:!t//!&h#HM!+CztGU!tS%!zT$GVQG!2\T%!z_UK!}V6J!}V9L!}VDL!}VDL!}VDL!}VDL!#B6-!|j%I!|j+I!|j+I!|j+I!|j7I!|jAI!|j>IO!'IBZ!9Q,%4M!|hcN!|h+!9P2+!+-q$WQGYp!+MT$!s$$!|h0!9Or04K!sO%!|h4J!|h=K!|h:!9OiL4M!|h@K!|hNQ!+=@~!w-$MQG[!+49K!+;5?M!|c9O!|cDO!|cDO!|cDO!|cDO!#;;/S!+-$HLO!+-$2!s8$!'pe-KS!'qN>!sg01!sg<!'^;<!sg02!sg3N!sg&!&27,zpp!'C@+L!'LV0K!zj%!sC-!'JH&!s@5!zy$!'JHTN!t]$!sl+!'JH2!;-~'4!;-~'4!;-~'!sX$!+;5?M!#5&@M!#5&=M!#5&[!9Xx%4Q!#5&bR!#5&'!9W}+!+#A$WQG]!v\$!uo&!#5&/!9We04O!sO%!#5&3N!#5&<O!#5&9!9W\L4Q!#5&?O!#5&MU!'iZ]G_!}nIN!}n4!+58,GaQG!&~[%!#4z:Q!#4z8S!#4zCS!#4zCS!#4zCS!#4zCS!#4z/T!#4/>P!#4/3P!#4/3T!#4/>P!#4/3P!#4/3T!#4/;P!#4/1T!#3m-P!#4/-!s@4!#4/YR!t]$!sl+!#4/2!;2B'4!;2B'4!;2B'!sX$!'|I1!#4,-Q!#4,@Q!#4,=Q!#4,[!9_n%4U!#4,bV!#4,'!9^s+!'x[$WQGc!vZ$!uo&!#4,/!9^[04S!sO%!#4,3R!#4,<S!#4,9!9^RL4U!#4,?S!#4,MY!#4,^e!|y?R!|y4!+,[,GgQGh!#3{@U!#3{8W!#3{CW!#3{CW!#3{CW!#3{CW!#3{/U!#3:>T!#3:3T!#3:3U!#3:;T!#3:1U!~x/T!#3:-!s@4!#3:YV!t]$!sl+!#3:2!;5f'4!;5f'4!;5f'!sX$!'uJ/!#38-U!#38@U!#38=U!#38[[!#38%Y!#38bZ!#38'X!#38+X!#38%j!vX$!uo&!#38/[!#380W!sO%!#383V!#38<W!#389X!#38LY!#38?W!#38M]!#38^l!|6?!9gv34!9gv,GnQG!2gS%!'qA:Y!#388[!#38C[!#38C[!#38C[!#38C[!#38/V!~O<X!~O2V!~5/X!~O/!s@4!~OZZQKV!sl-!~O3!;9='4!;9='4!;9='!sX$!'o69Y!~MAY!~M>Y!~M\!;6D%4]!~Mc^!~M+!'mP2WQGq!vV$!x=&!~M0!;5104[!sO%!~M4Z!~M=[!~M:\!~MM]!~M@[!~MNa!'{t]Gs!{K<Z!'yiB\!~'9^!~'D^!~'D^!~'D^!~'D^!~'0!9tJ-!v|$!}Y+!s@4!}YZ]QKW!sl-!}Y3[!}Y+[!}Y+[!}Y+[!}Y=\!}YA\!}Y>\!}Y6!'ydf_!x|6^!x|9`!x|D`!x|D`!x|D`!x|D`!x|0X!ww%!#3:'!9g01!}S%!w^%2SKYO2SKZ!$HS%KYfIQ!'yx$KX!|K<]O1QKYf2!'[p%!$]id!'yF9KO!&zgr!u#kG|Q!'w:6!u#u!'vw7!#6\%Q!'vw,H9O!wUmH1Q!'p0IjO1O1SK[!'p05!9Ga'!v7$p!9g^&o!'p0~!'p0+K!9tw$1Q3~!s2$SK\!'p0'!vEl5QH6f0QK[p!9DE$!uOs[Q1\QK\O2!u&'!'k|'!s5&!'hu^_QB2QKX!$;8+KYO2O!'h}&]QKZ!'h}z!&J@$!'hK9!sC&<!sC'!'hKN!7r6%4b!#BYbc!#BY'!7qK+4!7qK%H@!v\$!#6m%!#BY/!7q@04`!sO%!#BY3_!#BY<`!#BY9!7qFL4!7qF'SK]!#B\7`!#B\M!7qLMfb!'h05H=!$>J'c!'gnd!'m#>H>p+04^!w]/!'lf'c!w<$!sF%!wT4^!wT41Gfd!'^v$K^!vR&!84Z1!sH%OO2SK_!x$9!sH%QO2SK`Q!'lU0!sA%TO2!t&1!sB-VO2SKaQ2X!$/o&!wk81Gfef1O2Q!'lrB!#@^1!#@a%`!#@a8b!'f|&K!0ej$K!0ej9b!'f|&KdO2SKeO3SK!0ej9b!'f|&KgO2SKhO3SK!0ej9b!'f|&KjO2SKkO3SK!0ej9b!'f|&KmO2SKnO3SKo!,Z+,WQH!#4x$O2SKpO2SKqO3SKrQ!'g<'!'oK1QKr!z\`a!sg$!tB$!'oM1Kp!tw%sO<SK!%DZ$GQKr!u<$O2SKu!zf&!'o@$!u'%3SKv!zi3]!%=?'w!ye,HF!y^&!'f4$Kx!{a$I!s+$!'n=,HN!sM1yQHPO2SKzO2SK{O2SK|!y|'SK}QH!zy$~O2SL0O2SL1!'db&KtQL1Q!'d]T!v<$KsQKsf!&9l$CQKsO2!'^q$KuQL0Q!'^q'Kr!'[z%K!0e5/Kr!'+F%KdO5SL2!s@0!&vl$KgO5SL3!s@1_!s@$jO5SL4!s=,!&^E$KmO5SL5O2SL6O2SL7!'^q'K!0fb&KbQ6cQKq!s>'l!s>,9<QK!/uf&Ki!s>,?_QK!02j&Kf!s>-GQK!0eH&Kc!s>,>~QKe!'^q%`!'^q+Kb!&K^%!'^q'!&Km-!#@I^!'^qQMp!9~l&e!'^q,L!#?e$!#A#kSL9!uWm!'^qL!uS0!'^q&L:!uRqQDBeSL;O8QL9QL;!u^l!'^q$!wPu<!$Hd+DE!t|m;Q?<Q!vzuFeSL=!$Ls%KeO2SL>!$Lv%KdO2SL?!'^q1!|d&!'^q-L>QL?O6O=!wgsOQ?Q!wgv@!uG-O!t|mSQ?T!wgvPeSL!$Q\&KhO2SLB!wg'gO2SLCO6SL!0hV,DV!wj'!'^q-LBQLC!wjwgQ?i!wjv!'c]-Z!t|mkQ?l!wjv[eSL!'c]&KkO2SL!'c]&KjO2SLHO6SL!'Ae-a!wj'!'^q-LGQLH!wjv!'^q$!wju!'c]-e!wjm{Q?|!wjvfeSL!'c]&KnO2SL!'c]&KmO2SLMO6SL!'8]-l!wj'!'^q-LLQLM!wjw!'^q8M!#^TrSL!'co'dQIV!u6l!'^N9!u6tQ!'^C+KqO2SLP!'^C%KpO2SLQO6SLR!uX-\!uXk!&|CI!%MxD!&|CD!%M~D!&|Cf!%CT,!'WT|QI!6T5+j!%Lh44jp!'T<;y!#E7/4c!'T<4LS!yrsneQLPQLQ!'8^&L2QL7!#LC,!#MY%!#LC3!s>'!#LC2!s>'!#LC2!s>+!#LC$:QK!0X/,Kd!#4#&!'T%&L<QL=O8!s-%QL@Q!#>-/q!sU'!'T%-!#>-,!s[%EQ!#9w/u!s['!'T%-!#9w,!s[%JQ!#5h/y!s['!'T%-!#5h,!s[%OQ!}80p!}8~!}8~!}8~!}87!'QO{QIsQ!|7ut!|733QL6!|7,!#VP&!|73!s>+!|72!s>+!|7&:QK!0L<,Kg!z6'!'O-&L@QLAO8!s-%!{B4~!sU&!'O-/!{B-!s[%!{B1E3!s['!'O--!{B-!s[%!{B2v!{B~!{B~!{B~!{B7!'LT{QIy!{Bvz!{B34QL5!{B-!#^R%!{B4!s>'!{B&:!{?$_!s>,!yv&!un%!zt%FO8!s-%!zM48!sU'!uO%!'J3$!zM-!s[%!zM2|!zM~!zM~!zM~!zM7!'GY{QJ0!zMuJ1!zM/!zD+!#eY&!zD':QK!0C2,Km!yU'!tK%!#5E$KO8!s-%!yO3J3!yO~!yO~!yO~!yO6!'B^|QJ6!yOv7!yO-!%YS'Ku!&$;$vQK~Q!'@='JB!'@3$L!1c2,JI!#o\%!'?^$L!&23,JM!#ow/LV!s>'N!'?o$LWO2SLX!'?o+B!%BQ%!'&5$KF!'>1/^!'>1,LTQ7!'>13c!sU$!&'~0LUQLX!t,'I!t,4!&,Y0]!'/>$aO1QJJO6QLUQ!'5F2JKQ!'4o$c!sc$!t;2VQLW!t;'M!t;4!&,;0!'0S%c!'0S&LVQ!'0S2JSQJT!t;&c!t;0!t2&N!t24!'6%,^!'6%4N!'6%:c!0:,'!t/%!xt'v!xt%}QHQQKw!s2$xQK|!'/,&F!tN&!'5~$c!'5~T_Q!'612QH!6Lm&HK!'5~FLY!uq'L!v}4_!'6,$!v}$Kx!v}:K^!'2U1IQK{!uW'H!uW&!t4,!'5`0_!t4%OO1QJTO6QHI!t40`O!&3p5aO!0@P8!:lo$K_!t]2MQKz!t]'J!t]4!'5Z'Lf_!'5Z$JUO6QHM!tV&HB!tO/K]!tH2HBO2QK`!tA1KyQH!%Ij&!#~G$!+j4$QJKp+04ZQHNf[Q2TQ5p!%_5$!>~3,!?#T&!08/A!>~r'!>~$/SL!$ME&6!uh'O!uh4!'6#&JVf_!'5w$!'5l-O!'5l1JXQJYQKa!'4k4!u~$!'4e&\!'4e&LZ!'4eH!sr$!#SO$!85K$t!s+$u!s+$v!&/?Gw!sLHx!sLH!'4,~!'4,\!'43~!'43~!'43z!sg$z!&p621!&p6;!$WtG3!,T|%3\!%Qt0!:/P3!9Ha$O2SL[Q1\O2SL\!9/au]f!9/a&L\!tD$!%fx%!,Uw+3!,Uw%7CQL[!~N%!9#V>!,Uv03ZQL[!$8p0Q!uF%!$=D4!un&!tU$ZO2O1SL]!$=Q63!,UsL3!,Us:!t$$!$=GG3!,UsO!0CR$ri2|3U1!#C{$|i2}3U1!#q]$}i2~2U!s?%~i302U!s>$30i312U1!s2$!'3;$Hi323Wao!s9$2i333C0n!s3$3!s+%i342C!sd%4i353HKF!s3$5i362UI!s2$6i372UO!s2$7i384UPB!t3%8i394UST!sg%9i3:4UST!sB%:i3;3US!s3%;i3<3US!sN%<i3=3MO!|o$3=i3>1T!s1$>i3?3MZ!s>%?!s9'@3_H9pB013@i3A3HGR!s3$Ai3B3_H8!s3$B!~H7!~n/i3C3_H7!sS$C!sSED3_H6!sS$D!sSEE3_H5!sS$E!sSC!sF+!#77>t!sLHu!sLHw!sLHx!u-C!s+$y!sLHq!sL?2!vO$F3HIN!vO$Fi3G4HOUT!s4$G!t{Ci3H5Hstrm!sU$H!waEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2R!~3%Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!zwEZ2HC!sR$!#TU$wi3[2MF!s8$[!|'H!|wji3\3HR!tY%\!sSC!wNC!s+$q!wtE]2Zi!t@$]!sRE^2Zs!sR$^!tLG3P!v5G3Q!sLHR!x5C!sR$xi3_2MP!sX$_!w5E`2M!}K%`!x/ka3Hpb!sy$a!syHq!syEb3Har!sy$b!sSEc3Hsc!sS$c!sS'!#Iv:i3d4El!8[,$3di3e3Eh!s3%e!xxEf3Ew!sS%f!sS=i3g3HS3!sM$gi3h3HR!|p$3h!t/Ei2H!#80$i!u>+0!u>9!sX$Hi3j3Hn!{0%ji3k3Ha!s3%ki3l5Hsize!s5$li3m4Hbuf!s4$mi3n2P2!s2$ni3o3P1!s3%oi3p3P11!s3$pi3q3P1!tj$3qi3r3HDI!s3$ri3s4!t&+si3t3!t%'ti3u1X!s1$!#PW$Ti3v2m!sx%vi3w4reg!va%wo").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x60 (memcpy returned): wrap = 1 -> adler32(strm->adler, buf, len) ret +0x94; wrap = 2 -> crc32(strm->adler, buf,
   len) ret +0xa8 (E14c); wrap = 0 -> +0xac *)
(* ------------------------------------------------------------------ *)

Definition rbb_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrU.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! AddrU.f_crc32) : word)
  else ((waddr! (AddrU.f_read_buf + 0xac)) : word).

Lemma rb_b : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 <= ds_wrap X <= 2 ->
  0 <= buf < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R (rbb_pc X) m s6u_rom)
    /\ RBREGS R buf len /\ getr R 18 = zw len
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word))
    /\ (ds_wrap X = 2 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_ReadBuf6u ()) [] "#2m1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003ng005OS1BQ1Bg005mS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf4f3f2O<g00^RS1Df6f2f1O3g00=<S1Eg0077S1F!tf%7QS1Gf7g008SS1HQ!um$96S1I!tu$S1Jg009TS1KO3S1LO2g00:SS1Mg00;XS1Np,1p!uE%OO3Q1EQ!t$$Q1Gf7Q!sv$Q1IQ11Q!vG%PO1S1QQ!st%RO2Q1Mf2O1!s`AP!t-%S!s]&T!s]%3!s]%!sZ7!wd,U!sZ&V!sZ$g00<_S1WQ1W!vR&2FRO2S1X!s]'!s%+1!si+YO1S1Z!s2%[O1S1\O2O1S1]O3O2O2!tP,8!tP1!u+&^!tP&_!u+0Eg00=WS1`g00>3S1ag03\nS1bf6O1O2Q1`Q!s2%Q1U!t4%E!s:$af6!wI$>QS1cf6g00>mS1dQ1U!vK'!s%/!u8&e!s,%fO1S1gO1S1hO2S1i!s~+c!s~&Q1cf6Q!st,!sW$jO2S1k!tR0g03^GS1lg00@gS1mf9!t/%n!si$Q1n!sj-!{t$oO2S1pO2!u1$U\S1qQ1=!s%$Eg00V6S1rg00I8S1sg00W:S1tp,2fxf>!vq$;!wd11!wp41!s/'!tW$!s$%S1uO1S1v!s8,!s<%w!wV&xf<g00X<S1yO5Q!t?'0g03_aS1zf;O1f<Q1yO5!z[&Df0f:f9!zi20Q1_O2S1{Q1M!u~$!sE+BQ1bf;O1!u3$3!{J41!yD14O1S1|O1!tl&}O2S1~Q1MQ1lQ1mf<!u7&3S20!sm<1!sm%21!sm'22O2S23Q1Mf;!sc%4!sc<Z!s[+5O2S26Q1Mf:!s[%7!sX93!sX+8O2S29!wr4!zI/!wN32:!sb&;O3S2<O2O2O2!#5a$!v_5U!vZ%!uq%!u:%!tc+!tF6!y=/1Q1u!tC,=!s1,>!tN&?O3S2@!tN16Q15O1S2AQ1Fg00YHS2Bg00aHS2Cf0g00bPS2DQ2AQ28Q!s/%1}!s/&22!s/'5g00c0S2EQ2AO1S2FO3!s$%S2G!{p$cPS2HO3S2I!w#,2f1O2S2JQ1Gf@f1O2O3!td%i201rpB1120!t{%O2O2i211RpB0121!u4'!s+;f0!t3,9Q1LO2Q!#7X3:Q!#7:&5!zn4:Q!#6w&6!#6w0:Q!#6\$!#5f'!s[-;!sw+6!sw4;!sw+7!sw1;!sw/!s=,<Q!#6B&7!sr+`Q1aQ1b!zg$!#63&:!#635:!#53$:Q!#5L2!s?,!#590!},&!yF$S2K!sL$Q2KQ!#4t$Q!#4o,Q1rQ1s!#3G'BQ1xf@Q!#3[0Q1zf?O1!s>&!#3V,>f=!v40{Q1M!tC$!#3L0?!#3L9!#3#,@!#3#+L!sH,!~Z%?!s>%M!s>-!~=$>!s>%NQ!}6>?!}6/!t$$!sn%2NQ!|D22AQ!{/+!z~%D!z~/!zy3!ztU=!yc+8!yc4>!yc+:!yc1>!yc1!sY-?!sY+;!sY1?!sY,!s;,@!#86$2O!sW-!z?->!z?->!z?6>!y~%>!z?4!s?,!z?8A!z?%P!z?&P!z?EFQ1xfD!z?6CO1!s>&!z?-BfA!z?5A!z?4C!z?ED!tx%Q!yj%RQ!zB2C!s>%SQ!zB2B!s>%T!zB?C!zB/!t$$!sn%2T!zBEH!zBqA!yK+=!yK1B!yK7C!#4a'>!yH4A!yH-A!yH6A!y/%A!yH4!s?,!yH22Q!y<&Q!y<&fBQ!#JYQGfFfEO<!#Bv$H6S2U!yq$!#<H72!s;:1Q1YO1S2VO1S2WO1S2X!#>6-!sB$ZO!#>L1[!t371Q!sO5\!#=~;2Y!sR1O1S2]g00JE!um>O6S2^!v;1g00KOS2_g00KlS2`!sW$!{f&7O1S2aO2S2bfGfFO;!vH%MLS2c!w/PHfGg00NVS2dfFO1g00P1S2e!s2&QJS2ffFO1Q1mfFO1O?!{v+g00RcS2g!sD$2g!tk&!}e-g00T>S2h!sG%h!sG-!|]$2`!s?%!uM'!#=K$!#3X?KQ1xfI!#3X5HO1!s>&!#3X,GfF!#3X4F!#3X3H!#3XDI!x6&3S2iQ!#3U1H!s>%jQ!#3U1G!s>%k!#3U>H!#3U-!t$$!sn%2k!#3UDM!#3UFf0Q!|G%2[Q2\Q2]Q!yz3Q2bfIfH!yV$Q!yQRKfJQ2dfIO1Q2e!s,%f!s,$!vQ&!yB,Q2g!sF%!y=6Q2h!sB%!y87I!y89!tyTLfKQ2dfJ!ty%!s,$f!s,$1mfJ!ty4J!ty>J!ty;J!ty5!{1>OQ1xfM!{16LO1!s>&!{1-KfJ!{15J!{14L!{1EM!{1,lQ!{12L!s>%mQ!{12K!s>%n!{1?L!{1/!t$$!sn%2n!{1EQ!{1K!xbQNfMQ2d!th$2e!s,%f!tv%m!ua$!xb1M!xb>M!xb;M!xb7!s{-N!s{>N!s{;N!s{3!y]>SQ1xfQ!y]6PO1!s>&!y]-OfN!y]5N!y]4P!y]EQ!y],o!y]3P!s>%p!y]3O!s>%q!y]?P!y]/!t$$!sn%2q!y]EU!y]J!wd+P!wd>Q!wd;Q!wd5!s]-R!s];R!s]1!xA>WQ1xfU!xA6TO1!s>&!xA-SfR!xA5R!xA4T!xAEU!xA,r!xA3T!s>%s!xA3S!s>%t!xA?T!xA/!t$$!sn%2t!xAEY!xAQh!t;$!wF8U!wF1g00d0!#;_CWfVf=!#E[&e6S2u!sY/fW!sR'fVO8!sK%fBS2vQ1s!sB%fVO4!s>%gMS2wfVO1!s5%heS2x!sM'p!sM,ioS2y!tY+fW!vT$g00k7S2z!sz%g00l<S2{!vo&zfWg00mES2|!#iv$Q2bO3!#jp$_iS2}!uy$@!sw&0O1g00nSS2~Q1?O1S30O3O1S31Q!sP'!w:$1Q!s?%!w?%i221x!wD$!wB+!s$%!tP$!v21X!v2+W!v2$Q!v,%!s=$fW!u^$Q2wfW!v$$Q!u{%X!sV&!sC%!uv-X!u[+!sf$Q!ul-XQ!ug3Q!u;/Z!u;4!u65!}:>\Q1xfZ!}:6YO1!s>&!}:-X!wo&!}:0W!}:4Y!}:E!#K'&3S3!#Uy,!}:%Y!s>%!s`-!}:%X!s>%4!}:?Y!}:-!t$%!sn%34!}:E^!#=4J!xw1Z!xw+Y!xw/[!xw$Z!xw+Z!xw/[!sV$Z!xw5[!xf+[!xw3[!xwA]!xwH!tl'\!tl$[!tl+[!tl/\!tl$[!tl5\!t[+\!tl3\!tlA^!tlD!zc>`Q1xf^!zc6]O1!s>&!zc-\!vc'!zc/[!zc4]!zcE^!zc,5Q!zc2]!s>%6Q!zc2\!s>%7!zc?]!zc/!t$$!sn%37!zcEb!zcK!xU$^!xU$]!xU+^!xU/_!xU$^!xU5_!xD+_!xU3_!xUAa!xUF!tW$_!tW/`!tW$_!tW5`!tF+`!tW3`!tWAb!tWB!z+>dQ1xfb!z+6aO1!s>&!z+-`!vL'!z+/_!z+4a!z+Eb!z+,8Q!z+2a!s>%9Q!z+2`!s>%:!z+?a!z+/!t$$!sn%3:!z+Ef!z+Kw!t5%!x@'c!x@$b!x@5c!x/+c!x@3c!x@Ae!x@D!tK'd!tK$c!tK5d!t:+d!tK3d!tKAf!tK@!yc>hQ1xff!yc6eO1!s>&!yc-d!v>'!yc/c!yc4e!ycEf!yc,;Q!yc2e!s>%<Q!yc2d!s>%=!yc?e!yc/!t$$!sn%3=!ycEj!ycK!x4$f!x4$e!x45g!w{+g!x43g!x4Ai!x4B!t61h!s}+h!t63h!t6Aj!t6>!yB>lQ1xfj!yB6iO1!s>&!yB-h!v#'!yB/g!yB4i!yBEj!yB,>Q!yB2i!s>%?Q!yB2h!s>%@!yB?i!yB/!t$$!sn%3@!yBEn!yBK!ww-j!wf+k!ww3k!wwAm!ww@!sh$l!sy3l!syAn!sy<!xp>pQ1xfn!xp6mO1!s>&!xp-lfk!xp5k!xp4m!xpEn!xp,A!xp3m!s>%B!xp3l!s>%C!xp?m!xp/!t$$!sn%3C!xpEr!xpKzfn!wb3o!wbAq!wb>!sf$p!sfAr!sf:!xH>tQ1xfr!xH6qO1!s>&!xH-pfo!xH5o!xH4q!xHEr!xH,D!xH3q!s>%E!xH3p!s>%F!xH?q!xH/!t$$!sn%3F!xHEv!xHMr!wOAu!wO:fV!#dqRuftQ2dfsO1Q2e!s,%f!s,$1mfs!#dq%g00o5S3GQ1sfug0109S3H!tl&!wM&g011BS3Ig011aS3JO1g00EIS3KQ1BQ2dftO1O2g012@S3L!s:/O7!v]$!t'+3SS3M!t''UQ3I!s%$JO1O1S3NQ!sw&e!sc%Q!sr&e!sr94ZS3O!sr-!se+f!se1f!se-g015aS3P!sj$Q!$Db&!v^&1SQ1m!sS$6!sQ%6mS3Q!sQ$!sH$!sD'!#[3$187S3R!sA23!sA%9LS3S!wpPvfu!sj'<g01:ZS3T!sN$!vi&!u|&!uD&!sQ'5!yx,!#7$?yQ1xfw!}^6vO1!s>&!}^-uft!}^5t!}^4v!}^Ew!}^,U!}^3v!s>%V!}^3u!s>%W!}^?v!}^/!t$$!sn%3W!}^E{!}^J!z#%wQ!{s3!zp'!z+'d!u@$!z++!s5&!zk/xQ!{Z0!{M-w!{M1w!s`6!{H:!s`0f!s`0!{C$x!{C9w!{C&Q!{>%x!z{+w!{>&Q3R!s<2!w'%!{4Qyfx!se'<Q!{/-w!{/%!s,$!u'$!sL'!{/2!uv'y!vX<x!vX1x!vX3y!vX<!s`0f!s`0!vX$y!vX9x!vX1y!vB+x!vX-!s<1!vXWzfy!se'!vX0x!vX%!s,$!u'$!sL'!vX-!~_>}Q1xf{!~_6zO1!s>&!~_-yfx!~_5x!~_4z!~_E{!~_,XQ!~_2z!s>%YQ!~_2y!s>%Z!~_?z!~_/!t$$!sn%3Z!~_Dp+01@!~bP{!zD<z!zD1z!zD3|!zD<{!zD1{!zD3|!zD9{!zD1|!z-+{!zD-!s<1!zDW}f|!se'!zD0{!zD%!s,$!u'$!sL'5!}t7}!ut<|!ut1|!ut3}!ut9|!ut1}!u^+|!ut-!s<1!utW~f}!se'!ut0|!ut%!s,$!u'$!sL'5!}8Ep+01BQ1!s-$!$Hc6~O1!sA,!}A-}f|!}A5|!}A4~!}AD!t+$!}D,[Q!}D2~!s>%\Q!}D2}!s>%]!}D?~!}D/!t$$!sn%3]!}DHD!}DO!vD%!yo;~!yo1~!yo2p+01A!yr8!v='!yu,!sR$!yb'!sE'!y{&!sB8!z%V!y+$!tc&!sn+!z2/!s:&Q2e!s0+f!s0'!sX,5!}20!u_'B!u_<A!u_4B!uC/A!u_1!sB4!u_ZC!tc&!sn+!u_3A!u_+A!u_+A!u_+A!u_,!|uAF!|u&!$KA5!tU$!|x%!$KG2p!wQ+!|~4!un0!{['!sq&!}+FD!}+,^Q!}+1!sk&O3S3_Q!}/1!t^$!sA%`!}2>!tU+!}5'!t1$!st%3`!}5HH!}5K!yo'D!yo<C!yo4E!yS/D!yo1!sB4!yoZF!ss$!sn-!yo3D!yo+D!yo+D!yo+D!yo/!u1-F!tm/E!u11!sB4!u1Z!wG$F!sn-!u13E!u1+E!u1+E!u1+E!u1'!{xAJ!{x&H!{x9G!{x%H!{x6!vy%!{x8E!{x7G!{xHH!{x,aQ!{x5!$Ga$3bQ!{x5F!sA%c!{xBG!{x/!t1$!st%3c!{xHL!{xK!yA'H!x}/G!yA1I!sB/H!yA]J!ss$!sn-!yA3H!yA+H!yA+H!yA+H!yA,!th'J!th/I!th]K!ss$!sn-!th3I!th+I!th+I!th+I!th%!{%AN!{%&L!{%9K!{%%L!{%6!vV%!{%8I!{%7K!{%HL!{%,d!{%6!$GY$3e!{%6J!sA%f!{%BK!{%/!t1$!st%3f!{%HP!{%K!x0$L!xx/K!xx]Np+01M!vA-!xx3L!xx+L!xx+L!xx+L!xx'!tJWO!tO$!sp&M!tJ6M!tJ+M!tJ+M!tJ+MO1O5!zBAR!zB&P!zB9O!zB%P!zB6!v6%!zB8M!zB7O!zBHP!zB,g!zB6!$H>$3h!zB6N!sA%i!zBBO!zB/!t1$!st%3i!zBHT!zBK!xZTQ!w/&m!u^'!$C&$1;eS3j!sG$O1Q1E!s}&!s6+Q2yg01=5S3k!t4C!w%-8p+01!tE%!v%%2!x]$Q!%'B+1KO2S3l!s/$!#l<2p+01S!#}8@!ze1Q!ze+Q!ze+Q!ze+Q!zeEV!ze&T!ze9S!ze%T!ze6!u[/!ze2Q!ze7S!zeHT!ze,m!ze6!$Jb$3n!ze6R!sA%o!zeBS!ze/!t1$!st%3o!zeHX!zeG!sD%f0Q!yv%S!yv2T!yv'Q!yqLS!yq'U!sg%!yq-TQ!yc>V!$'uB!td,U!tdUT!td'V!sg%!td-U!td?W!$#R>!{G1U!{G+U!{G+U!{G+U!{GEZ!{G&X!{G9W!{G%X!{G6!uK/!{G2U!{G7W!{GHX!{G,p!{G6W!sA%q!{G6V!sA%r!{GBW!{G/!t1$!st%3r!{GH\!{GO!yT,W!yTUW!yT'Y!v6%!yT-X!yT?Z!$-$B!tRNX!tR'Z!tW$!tR/Y!tR?[!$%u<!z~1Y!z~+Y!z~+Y!z~+Y!z~E^!z~&\!z~9[!z~%\!z~6!uI/!z~2Y!z~7[!z~H\!z~,s!z~6[!sA%t!z~6Z!sA%u!z~B[!z~/!t1$!st%3u!z~H`!#7GO!yBOZ!yB'\!tu%!yB-\!yB?^!$09Ap+01]!sg?_!$0::!z%1]!z%+]!z%+]!z%+]!z%Eb!z%&`!z%9_!z%%`!z%6^!t0%!z%7]!z%7_!z%H`!z%,v!z%6_!sA%w!z%6^!sA%x!z%B_!z%/!t1$!st%3x!z%Hd!z%Q!vc%!xW?b!xWI`!xW+`!xW+`!xW+`O1O5f0!sZ2a!sZ+a!sZ+a!sZ+a!y3%!v<'!$$;&!tb$O1O2Q2_Q1U!$iv,2S3y!xE/!#u;&!sX-!$jJ6!#kA&!sM-h!sM2g01>@S3zg00F\S3{!tp&bO!v9$!s5$!sW&1S3!#oU,Bg00C\S3}g01?OS3~g01?oS40!sA$1@OS41!sr/O2O1S42g01AkS43!sA/S44O2Q3}Q3~Q!sf$Q!sa%!tF'O2S45O1S46Q!s_%!s?/7!ta&`Q1aQ!so$1`Q46Q4!y0+O!#_iCg!}?&e!}?9d!}?%e!}?6c!u;%!}?7b!}?7d!}?He!}?+4!$S]2!sk&O3S4!$S`2!t^$!sA%:!}?Bd!}?-!t1%!st%4:!}?Hi!#PJI!{D5d!#ra$!{2<e!{2Ie!{29Q3zQ!{$+!vc$Q!zq0!yz6!w4+!z]$;Q!zX+!%R+$4<O2Q!yz2<!yz,;!yz1!uH7f!uHIf!uHFf!uHKf!uH,=!uH,!s<$S4>!uH5>!uH,=O!|BJk!|B&i!|B9h!|B%i!|B6g!t[%!|B7f!|B7h!|BHi!|B,!$O`-!|B'!$Oc$4@!sA-!|B'g!sA%A!|BBh!|B/!t1$!st%4A!|BHm!|BWe!u1'!yXFi!yXFi!yXKi!yX,B!yX,!s<$S4C!yX5C!yX,B!{x>!tw$j!twFj!twKj!tw,D!tw,!s<$S4E!tw5E!tw,D!{OIo!{O&m!{O9l!{O%m!{O6k!tY%!{O7j!{O7l!{OHm!{O,FQ!{O5!$RB$4GQ!{O5k!sA%H!{OBl!{O/!t1$!st%4H!{OG21!{OWf!u1'!y/Cm!y/Km!y/,I!y/,!s<$S4J!y/5J!y/,I!z~2!tN/n!tNKn!tN,K!tN,!s<$S4L!tN5L!tN,K!zUF23!zU%21!zU820!zU$!sD&!zU1o!tW%!zU7n!zU620!zUG21!zU,!%UX-!zU&20!sA%NQ!zU5o!sA%O!zUA!tU%!zU'!t1$!st%4O!zUH5!zUM!x^-!u-$!x^G!uv&!x^$P!x^+!s<%S4Q!x^5Q!x^,PO!#6+2!t/72!t/,R!t/,!s<$S4S!t/5S!t/,R!yeE7!ye&5!ye94!ye%5!ye523!tU%!ye622!ye74!yeH5!ye,T!ye64!sA%U!ye52!s~$S4V!yeB4!ye/!t1$!st%4V!yeH9!#5<P!x?74!x?'!x<,!s9&!x933!v30!xE'!sx5!sF&!s&$2!sf66!sfB6!sf,!yDA;!yD&9!yD98!yD%9!yD67!t6%!yD76!yD78!yDH9!yD,W!yD68!sA%X!yD67!sA%Y!yDB8!yD/!t1$!st%4Y!yDH=!yDK!wv18!wvB9!wv,g01CIS4ZQ1!#N//2!%i%%B!$B>'2<!$XC;f0!$X6'p+02;!t&$7i231z!tr$3frQ3yfEO6!st,;!$Y9=y!su0!tX$O7Q!tr0e!t7+!tr0=!$NS1!th,!sW$<!sq%!tc&o!#GB+fB!tj/<!$OA2!sN+!st0;!tg7f!t6+!tg0>!$Es1!tg,!sW$=!tg0l!#@Z+f?!tg/=!$Fa2!sN+!st0!u]&g01Ce!#|sB5flushp,2ra!#}$1,2HHO!$|#$EQ1`!s?&spO2S4[!s7$2spQ1iO2S4\O2S4]!sR+Q1ap,1SO2S4^Q1`Q3}!$>M$!%uY:!%^_$!}A%!s$2S4_O2!t4&`O2S4a!t4'cQ1a!y[+!{S%3}!yl,3y!s^&O2S4b!ti/!xL+!s[,M!s[7c!s[1O!s[3!wQ'!#_Z%!#EU'2!sj-d!sj0!$lO&!sj+!$l`-!s[,e!s[0!&-B'2S4f!s^&!s:'!vq4!#[H%S4g!s,%hO2S4i!v^&jO2S4k!t'/g01E9S4l!y$$!tf-!s8+Q47O2S4m!tj+n!sb-0`BS4o!sb-c!sb$!s8'!{y&3|O2S4p!uV-qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2Q1EQ4]Q4x!#9I@C!#9I%A!#9I8@!#9I$A!#9I5?!}O$!#9I7>!#9I6@!#9IGA!#9I+y!sK,!#9I'@!sA%z!sA-!#9I&!%u^$4{!#9IA@!#9I-!t1$!st%4{!#9IGE!#9II!wA&EQ4aQ4w!wJAG!wJ&E!wJ9D!wJ%E!wJ6Cp+02B!wJ8B!wJ7D!wJHE!wJ,|!wJ6D!sA%}!wJ6!$N6$4~!wJBD!wJ/!t1$!st%4~!wJHI!wJK!wA%EQ4bQ4v!wJAK!wJ&I!wJ9H!wJ%I!wJ6!ta$F!wJ8F!wJ7H!wJH!%j=+50!wJ6!%j@$51!wJ6!$I`$52!wJB!%jF-!t1%!st%52!wJH!%jIJ!wA&EQ4cQ4u!wJAO!wJ&M!wJ9L!wJ%M!wJ6Kp+02J!wJ8J!wJ7L!wJH!%fV+53!wJ6!%fY$54!wJ6!$F%$55!wJB!%f_-!t1%!st%55!wJH!%fbJ!wA&EQ4dQ4t!wJAS!wJ&Q!wJ9P!wJ%Q!wJ6Op+02N!wJ8N!wJ7P!wJH!%dC+56!wJ6!%dF$57!wJ6!$C1$58!wJB!%dL-!t1%!st%58!wJH!%dOJ!wA&EQ4eQ4s!wJAW!wJ&U!wJ9T!wJ%U!wJ6Sp+02R!wJ8R!wJ7T!wJH!%cL+59!wJ6!%cO$5:!wJ6!$?n$5;!wJB!%cU-!t1%!st%5;!wJH!%cXJ!wA&EQ4kQ4r!wJA[!wJ&Y!wJ9X!wJ%Y!wJ6Wp+02V!wJ8V!wJ7X!wJHY!wJ,<!wJ6!%]G$5=!wJ6!$;q$5>!wJBX!wJ/!t1$!st%5>!wJH]!wJK!wA%EQ4nQ4q!wJA_!wJ&]!wJ9\!wJ%]!wJ6[p+02Z!wJ8Z!wJ7\!wJH]!wJ,!#uB52!%Z-$5!#uB52!$8=$5!#uBA!tU%!wJ'!t1$!st%5!#uBG2a!wJKnQ4qp+02A!%:ZQp+02`!w`%!#V[$^!$0=&!s0%f!s0'!vN%^!%x_&!#T0'`!%1pD!t,$O1!%1s,!s8+!$~D,!ss&!%#%8!si4e!si>!$uK8!si4f!si3P!si+!$l#9!sT$!$l#/2`!sI$!sE-!$cY+!sB5!xt$!$TuS2a!tc&!sn+!$ZQ12_!wz+_!wz+_!wz+_O!%:`Kp+02d!}Y&b!}Y9a!}Y%b!}Y6!y^%!}Y8_!}Y7a!}YH!%]p+5!%Je-!}Y'!%]s$5CQ!}Y5!%]v$5D!}YB!%]y-!t1%!st%5D!}YH!%]|J!z`+b!|@Ia!|@4a!{U6c!|@?b!|@4b!si9!|@=b!|@4b!|@6c!|@<b!|@4c!{|/b!|@1!sB4!|@Zd!tc&!sn+!|@3b!|@+b!|@+b!|@+bO!%;q:!t'$!w9?c!w94c!w96d!w9?c!w94c!w96d!w9<c!w94d!vu/c!w91!sB4!w9Ze!tc&!sn+!w93c!w9+c!w9+c!w9+cO!%<RIp+02h!#4Q%f!#4Q8e!#4Q$f!#4Q5!tX&!#4Q6c!#4Q6e!#4QG!%d^+5!%Rn-!#4Q&!%da$5!$,:-!#4Q&!$?#$5G!#4QA!%dg-!t1%!st%5G!#4QGj!#4QRf!{I?e!{I4e!{I6g!{I?f!{I4f!{I6g!{I<f!{I4g!{,/f!{I1!sB4!{IZh!tc&!sn+!{I3f!{I+f!{I+f!{I+fO!%=W8!t%$!vL?g!vL4g!vL6h!vL<g!vL4h!v0/g!vL1!sB4!vLZi!tc&!sn+!vL3g!vL+g!vL+g!vL+gO!%>/J2l!~m&j!~m9i!~m%j!~m6!x@%!~m8g!~m7i!~mH!%j1+5HQ!~m5!%j4$5IQ!~m5!$AR$5J!~mB!%j:-!t1%!st%5J!~mHn!~mSj!z\?i!z\4i!z\6k!z\<j!z\4k!z@/j!z\1!sB4!z\Zl!tc&!sn+!z\3j!z\+j!z\+j!z\+jO!%>M92l!u_<k!u_4l!uC/k!u_1!sB4!u_Zm!tc&!sn+!u_3k!u_+k!u_+k!u_+kO!%>MH30!};&n!};9m!};%n!};6!wQ%!};8k!};7m!};H!%nT+5KQ!};5!%nW$5!&jY-!};'!$C>$5M!};B!%n]-!t1%!st%5M!};G32!};K!yo'n!yo<m!yo4o!yS/n!yo1!sB4!yoY3!x&$o!sn-!yo3n!yo+n!yo+n!yo+nO!%>M730!tm/o!u10!sB5!u1Z1!zo&!sn+!u13o!u1+o!u1+o!u1+oO!%>MF34!{x%32!{x831!{x$!sD&!{x0!vy&!{x8o!{x631!{xG32!{x,!$D'-!{x&3!sA&OQ!{x43!$Da$5P!{xA!tU%!{x'!t1$!st%5P!{xH6!{xK!yA'2!x}-!u5$!yA-3!sB/2!yA]4!ss$!sn-!yA232!yA'!s0%f!s0'!sX,!%>M034!th/3!th]5!ss$!sn-!th33!th+3!th+3!th+3O!%>MD38!{%&6!{%95!{%%6!{%6!vV%!{%733!{%75!{%H6!{%,Q!{%65!sA%R!{%6!$E}$5S!{%B5!{%/!t1$!st%5S!{%H:!{%K!x0$6!xx/5!xx]8p+037!vA-!xx36!xx+6!xx+6!xx+6O!%>M\39!tO$!sp&7!tJ67!tJ+7!tJ+7!tJ+7!$wBC3<!zB&:!zB99!zB%:!zB6!v6%!zB87!zB79!zBH:!zB,!$L~539!sA%!$L~53!$F{$5!$L~A!tU%!zB'!t1$!st%5!$L~G3>!zBK!xZT;!w/&m!u^'!&<k$j!sB$O!%7P/!s6&!%#LN!vw$!wy$<!sg%!uw$2!xS$;!$y2=3=!%>5M!tf$!zM%;!zM+;!zM+;!zME@!zM&>!zM9=!zM%>!zM6!uM/!zM2;!zM7=!zMH>!zM,!$N/53=!sA%!$N/53<!sA%!$N/A!tU%!zM'!t1$!st%5!$N/G3B!zMG!sD%!%>5&!tA%!yc->!ycU=!yc'?!sg%!yc->!yc?@!%>5K3?!tdU>!td'!t:$?!td/?!td?A!%>5K!td$!{G%?!{G+?!{G+?!{GED!{G&B!{G9A!{G%B!{G6!uK/!{G2?!{G7A!{GHB!{G,Z!{G6A!sA%[!{G6!$DH$5\!{GBA!{G/!t1$!st%5\!{GHF!{GO!yT,A!yTUA!yT'C!v6%!yT-B!yT?D!%>5l!wT$!tR$D!tW$!tR/C!tR?E!%>5I3C!z~+C!z~+C!z~+C!z~EH!z~&F!z~9E!z~%F!z~6!uI/!z~2C!z~7E!z~HF!z~,]!z~6E!sA%^!z~6!$G|$5_!z~BE!z~/!t1$!st%5_!z~HJ!#7GO!yBOD!yB'F!tu%!yB-F!yB?H!%>5D3G!sg?I!%8\G3G!z%+G!z%+G!z%+G!z%EL!z%&J!z%9I!z%%J!z%6H!t0%!z%7G!z%7I!z%HJ!z%,`!z%6I!sA%a!z%6!$J[%b!z%BI!z%/!t1$!st%5b!z%HN!z%Q!vc%!xW?L!xWIJ!xW+J!xW+J!xW+JO1O5g01F@S5!$5RC!$`l@!&GP&!s%%NO1S5dO1S5eO1S5fO1S5gg01GPS5hg01H;S5iQ5g!sV&5gO1S5jO1S5kO!'^W$I!'AQ$5lQ1JO2S5mg01HSS5ng01I8S5oQ1BQ5iQ3~Q1cg01IWS5pQ5gQ5lg01J9S5q!sH$lO2Q5kQ1JQ!s7%!st%rO<g01JSS5s!$iF13K!y^$2S5tO1!$`=&~Q5!&I#$5sQ45O1S5u!sA&46O2S5vg01K8S5wQ1UQ1hO2S5x!$b3%1UO2S5y!$_f&h!uU&aQ1i!x_'!s+%S5z!sK'!sY${g01K`S5|g01L<S5}!t&%f1O3pB0000i242Ha!yR$4S5~Q5{Q5|!si'!t'/124S60Q!tl&oO2S61Q!ta,o!ta,p!ta262!s|&!tL&o!tL,!tF&63!tF1p!tF34!tF'jO2S65!tF-j!tF,k!tF36!tF1j!tF57!tF1k!tF38Q2Eg01L`S69O1g01MLS6:Q!s3'lS6;Q1B!s3$NJS6<!s3+hS6=g01OLS6>!s;'P7S6?g01PVS6@Q6@g01Q6S6Ag01QVS6!'n=$1RAS6C!z3'g01RdS6DQ!s9%!z5$6EO4g01SKS6FO7g01SkQ!t3&Q6AO2S6Gg01TMf0f2Q5qQ2Bg01U?S6HO2S6IQ1F!s9&_f0f2O2Q6HO3dg01VK!t2$af1O3O4S6Ji254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q5mf0i287__arith!s<$8i298__sat177!s8$9i2:!s8'8!s8$:i2;!s8'9!s8$;i2<!s8&80!s8$<i2=!s8'1!s8$=i2>!s8'2!s8$>i2?5cstr!sY%?i2@4cstr!s4$@O4O>Q2z!#4I$g01VjS6!uh%Bg01WGS6Lg01WcS6M!s<%O2S6NQ5gg01XC!#4V$1S!#4c&!#5',O6S6Og01YPS6P!sa%!yd$aO4S6QO4S6RO3g01Z0S6S!sF&6RO3!#78$1!$i3$!#nY%g01ZMS6TQ1;f0O2S6U!{F%6UQ4!$hz$6Vf4f1f2f1!sG%WO2i2A2Hx!{:$A!s+$2Q1<Q6V!#89/O!#890!sQ$1122Q!#7Zc5jQ5hQ5i!s/$!#6x,eO1S6X!zs&YQ5nQ!#6n0Q5pQ5jQ6X!#6S%6X!#6d+rO<Q!#6T4!$\+$2S6Z!#6T-6Z!#6T$uQ5vQ5xQ5zQ5~Q60Q61Q62Q63Q64Q65Q66Q67Q!~2$!}x$Q!~$&Q!}{&Q!}v&Q6=!|_,?Q!}b$Q6AQ!}X$!}@&!tz$6DQ6EO4Q6FO7Q6GQ6J!|8%!|+%!{{&6Yf!zM%!{R%!{F%:!{L%!{@%!{4%!{$%!zw%!zo6Q!zj'Q6LQ6N!vW$OQ!yu%[O3Q!yp,[!yp1!$pG+!yb/m!yb%\f6f1Q6W!#>|%!yT/\!yT0Q!yT:g01[7!x~%!yT,!|04p,2HLO8!#AA$g01\HS6]p,1S!y3&^Q1a!|1$\h!srMc!$wz'g01^9!s_Q!$tr,g01_M!u9QQ6]!$uG,!u9$_!u9'`a!tXR!$w%+g01b3!sdR!$v$,g01cC!seKg01dS!sj'!$v0-!uV$4p!uE$!sz$dm!~~aO!#5:'a!s;$O2!$}A$FRp,1KO2O2g03a8!#tB%X!#}<:3!%p>$2DO7g01gGS6`!sY+!$yv14gO1S6aO2S6bQ5k!y;$5g03bB!sX&Y!t3<!$\s%EO7Q!t-+Y!$z~6[O1O1S6cO2S6dQ5k!#Jc+!%pu$5g03cLp+03!'8p'!sr$!#yz$5!t+,Z!%#r'\O2S6eQ5e!#JK%Y!sm%25US6f!s:&Z!#L6,2g0267S6g!#K%/!sH/3g00YhS6h!sd7O2Q!s?+!%kG-2Q2BQ!s{2!$Zk1!#O:>!%fI%3!%fI32BQ1<f2!'y3B!s%+!'bq'V!#NT%!s$8S6i!'yN$6j!t0%!uK,!%e:%2S6k!tC:!tL7!%$6$!t99l!t9&m!'|h5!'{1,6n!sN&on010!s#$20000!s401!vC,!#R90^p+03!%iH73!%iH63!%iHG3`!th%!&r|$6q!#R<5!%iK$6r!#R<5!%iK$6s!#R<A!%iK-!t1%!st%6s!#R<G!%iKGf1!tA0!'=^/S6tg026ZS6ug027;S6vg028DS6w!|{&_g029KS6!z`$ag02:PS6yQ1BQ2DQ1B!}>$!s0$Q1X!s/'!~W'!sH%+03\!s1,]!sK'b!vE&!s6'!w='^!w=%zQ2EQ!&LV$!s$/g02:mS6{!s0$<5S6|g02=9S6}O4S6~O3S70g02G4S71g02@9S72!#S%0!s%d5kO1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MQ6aQ5kQ72Q!sA%NO4S7OQ2DQ!x4$>>S7PQ2Hg02?GS7QQ7Ng02ABS7RQ1aO1O4S7!x&$6vQ!sO'BKS7Tg02C=!y:$!+6^'7UQ7NO2S7VQ!sd-W!sd'1Q7NQ1\Q5eQ!w5/!tv%XO1S7YO1S7ZO1S7[O4S7\!tF/Q7QQ7[!t#$UO1S7]O4S7^!sH1T!sH'I!ta+_O4S7`!tQ-MQ6c!v/&3IQ!t<%aO1S7bO4S7cQ2EQ6!&sb$7dO3S7eO3S7fO3S7gO3S7hO3S7ig02RAS7j!{e'Q!#;W'p,1Sf6g0257S7k!{b'1B!|l%!sD$0O3!}+$3S7l!#H[5!'GF$2S7mO1S7n!#H^+7m!s>%o!#Ha$g01m]S7!#<T%JO2S7qQ!%<4$1a!s7&r!s4&6^!#Tr17s!#IH/7p!#BV17tQ4fQ!sf,_!sf3u!#I|;1B!#J#2g022kS7vQ1Bf!u8$w!#J1Gg023mS7x!v\$3O2S7yg024PS7zQ7y!#J>Ai2B4__x1!w0$BS7{!wJ+f0!wH%1!s>$|f0p,1SO1!#JjLi2C!#R~&3!s8$Ci2D!s8'4!s8$D!#K6$S7}!#K9$Q!#He&dQ1UQ2_Q1JQ3~!#3'%~O2S80O2S81O2S82g02SLS83!sX$81Q5hQ1E!xH$!'Cd$!sM%4O2S85!s@1!t,/!x5$86O2S87O2S88O2S89g02SoS8:Q4^Q84!s+$8g02TXS8;Q4^Q4^Q5qp-0Q4^O2O3Q5n!vV$BQ1c!vY$!#L7&c!s=%g02U>Q1c!#S;$O1i2E1y!sJ$E!sP%S8<!{|'!#QD$!w3$2Q81Q87g02U\S8=!t1'!s%/d!t=0!s19d!sS&!t#$g02VBS8>!tg+VeS8?Q1d!tj&4O2i2F1m!sc$Fi2G1n!s1$GS8@Q1UQ1U!#bb&UO2S8AQ80Q86Q!tl82_!tlE!sJ$!tl+Q!tg'Q8?Q2_!tb,!t]%!tX'B!x$%Q5rQ7~Q1Jg02WIS8C!#U8%!s%%3~Q3~!tD:5o!t>&3~f0O1!t-&2S8D!#UX,OBOBS8EO<O6S8FQ7nQ!#3Z&Q7qQ!~y3tQ!~K>!#au$!y}%G!#au+86!#au'87!#3A18H!#au/86!#au38I!#au/!sh0!sF$JQ!#3k4Q!#3\+g023IS8K!#3a6g02Q9S8L!#3}8!#WGD1aO2S8Mg02PRS8N!#47+S8O!#4|BOLS8PQ1BQ7y!st&4_!|t$8Ng02WnS8Q!t7-!zE$RQ10Q!%sF%8S!t9+TO7Q2~Q6@O1Q!uB:!t]B!tR$DQ!t@%8RQ1;O3S8U!t0+VO7S8WO8!#6^:!wq$BS8X!tz$!#Q>%f0O2S8YQ1`Q3}f0Q!%NP+8ZO!%[u+f1O2S8[Q1cf1!+1X%S8\!xQ-BS8]!#7>$p+01WO2!#7CL!#77$!#7'$i2H!#7=&!u2%Hi2I!s8'!u>%I!#7O$!#7L$O4O3O6O8Q1qQ6:!'iX$8^Q8!#{J'>Q8^O1S8_g02XQS8!#Pz&`Q1MQ3}g02K9S8aQ!#G-$bQ!#G%S]!s1,^!#G%/_!#G%4_O1O1S8b!#G%8Q6{O3Q6|Q6}O4S8cQ7MO2S8dQ6aO2O1Q5kO4g02YRS8eQ8^!x$%fO!'oY%g02Z4S8gf0O1Q8aQ8c!#C`$8hO3O2i2J2bs!xp$JO2eQ!#I}+Q6~Q7OO4eQ6uQ6vQ70Q7SQ7h!#3j_!~J@Q!~E9!{bA8MQ6D!}q/i!|\'g02J8S8j!szU7yQ7zQ8M!sz&!y^$!|JBk!x>$c!|G+l!#@/%1!#^2%2J\S8m!#6;-!|+'n!|+%fH!|%[!{]/!#bo&BQ8a!x/$NO2!s1'!#I=%2S8oO3O1!xZ4S!xZ1WQ7gf>!st1VO2Q8oO3!sb4W!sb1\Q7fQ!#Gy-!#ZQ,^O1!s0,f4Q7k!|%,!sB$B!#S72!#H4+!z:`7{Q7|f0!s~&iO1!#DWN!w7<6]!u2/!#DB1eO1S8pO2S8qO2S8rO2Q83!sV-8r!#D@%!#I_%!s?'O2S8s!ye$!sQ-O2S8t!#6y$!sC3!tF/2aO2S8uO2S8vO2S8wO2Q8:Q8sQ8t!s+$wQ8;!s/$s!#DN%8s!#DNA8<!x&7!#BB&!u',Q8rQ8vQ!#D4^!#CG'8AQ8qQ8u!#C<_!#Bc-8pQ2aQ!#B^M8DQ5eQ2a!u^&2aO2!#BN&xO<O6!zKB!#B,%!wO$y!#B,,u!#B,+v!#B,2z!#B,0u!#B,4{!#B,0v!#B,2|!#7#v!#?}\8NQ8R!#7A'}!#@yt0!+dN$3!#7Q&7!#7QD~!xj$EQ8YQ1`f0!#B|$90!|h&!#@Y&!+fk'9!#g/$!w/0BS91!#3P'k!$6A$Y!#7f_H!s+$!#@Q;!#@I-8_Q!#@<2Q8hQ!+l1$Q5eO4Q!#><+Q!#>70[O2O3!#Jh%!#>-6\!#7n0^Q7e!#6r^p-0p-0!}m-DQ69g02L>S92g02LjS93!#@2$MSS94Q1BQ5dO2S95g02cnS96!sD%dW!s-%FVS97!#kJ%S98Q!sY%3JO2S99!#ae%N<S9:O2!{N'O3!#Wb-MS9;Q1BQ!s+%!#zt%f3Q!s<9!#X6$3O2S9<O4f3!sA'O4O4S9=f1Q!st?!sd%2O2!s_3>!s71!#A6_!#@:$!#K-%!#n]&S9?!#YJ&!|~+!~9P!#BQB8NQ!#Zk$2WO2!~>'9@g02Q]S9A!sc7f5O6O7S9B!ta~!ta$11Q1!'D5$!tf'CQ!ta:6O6S9DO7S9E!td,!#D_\R!#D_,O8!#48Bi2K4__x!}C%Ki2L4__x!#@w$Li2M4__p!#^1$Mi2N4__p!sP%N!|c3!#^H%!#lR,9F!#N^+!z{$Gf4O2S9HQ1EQ9Gf6O2S9!#mr$Bf3!#nN$!#Es3!#F#1!s+$K!s+$L!s+$M!s+$Nf0Q4`Q4j!#x},1S!#BB+f;p+01Ap+01UO8!#5w]!#F_:[O2S9J!s4']O2!#FZ7^!#5-0`Q7df!&0=&!sd,_O2!#FZ5`!sb1!#g}'!#F_/dQ5kQ6zQ6zf5!#FQ%6z!wd+Q8b!#FCr!#PI&!&GL$9K!#FKj6zQ81!#E~$!s1$!#Ew/6zO2S9LQ1c!sN'S9M!#<#$!s<,7O2S9N!#EL$9LQ9M!s+$NQ8;!s/$L!#EL%9L!#ELD!vo$!$4i&z!#bJ&Q!#^-$!vf`8GQ8HQ8IQ!#\oB!#4T;W!#38+!#YRD9OQ!#?[+cf0Q1pO2S9PO2Q!#X|19Q!xL/k!xL%Rp+03V!#?G~!#?GCdQ6c!#Vl'!#?G<b!#?GAcO4eg02^IS9S!|`%O2O6!s$/g02^jS9T!s]/!#rQ%OQ7iO3O4S9UeQ9Ug02`2S9VQ6v!t5,`Q8cO3!sX'c!s/'!#s='!#sm'!#t@'!#u''!#ur'O!#s@+!s$%S9WO3S9X!s2%Yf0O4Q!tp+`Q8cQ9YO4S9ZeQ9Zg02aAS9[!v>$<!#}O%cQ1LO2S9\!+z?3!sD&RO2S9]!$#3/9^!sN6TO2S9_!$#v/9`!sN6VO2S9a!x+&1XQ97Q1[O1S9bO2O1S9cO3S9d!s_6_O2S9e!tW1fQ5|O2S9gO2S9hO2S9iO2p+03YQ9[Q9^Q9ip+03U!s4$`Q9hp+03Q!s4$dQ9gp+03P!s4$fQ5|p+03OQ1KO4!s$'!tT,9\Q1MQ!#_]'c!#_]T^!s1,_!#_]/`!#_]'6p!#_NF9jQ7MO!,7-1!wh$Q8aQ9jQ72Q7XO1S9k!vp%l!sO0_!sO1YO1S9m!su4a!sL+g035o!sQ$KO1Q7RQ9b!#CP$n!s[4eQ!t:$5|!$+%+S9oeQ9oeg02a\S9pQ9j!v^%2DQ6M!#Gb$beS9qO2S9rQ!$Gj$9qQ1JQ7MO4Q2DQ!s=0QQ9k!s=6SQ9m!s=6UQ9n!s=6^!sk&EQ9r!w2/S9sO3S9teQ9tQ9[Q!#uN0!$3F:!s%~!s%^:O1!s$SS9u!sKE!s$AS9vO1S9wO2S9xO2S9!&3;$!#\6'XO2S9zQ1c!~X$!sM${O2S9!&/>$EQ4f!sB$!|K'!sH%}O2S9~!so/!#3i$2S:0Q1c!|`%1IQ9uO1S:1O2S:2O2S:3!sY3`O2S:4!sY&`!t+%:5O2S:6!tu1!}N$!#br$:7!#]h+aO1Q7UO2S:8O2S:9!s[1!#;a&a!v#$::O2S:;Q1cQ::!yS&9v!sA%<O2S:=O2S:>!#4n$:?O2S:@O2S:AO2S:BO2S:CO2Q9[Q4^Q9x!$'I5!t5$O2S:DO1S:!tT'3~Q:D!s>%F!#Ry[Q!#Z'q!#LS93O6S:GO7S:H!#@A+O!#@AB!#K@$S:I!#K2&EQ8Yf!uh$JQ8[!#J93MS:Kf0Q4`!#rI&XO3!#@=]!#Eh&:EQ!w$~!w$P:GQ8TO7S:L!ve+!#]AE!#TH$!{j%!#mg&S:N!wEKO!wE+f1Q8ZO2S:P!#]8$!sy%Q!wO7Rf0Q4^!wOpO4Q9[Q9|Q:C!s/$zQ9{!wcb!#Q~3!#[i+Q92Q93!vW$!#[#$NO2S:S!s:1!+1d%2Q!#[@$Q!#[;0S:T!xa+!#ZC62!s<85!#ZS%5O2O4f5!#ZD-!#[395!#[3/4O2S:U!s_2!#[3O!z;:9@!~=;7O6S:V!#[0[!#Xk<8O6S:W!#\1x!#ZH+!#]F$:XQ!$&_-!ta;9O6!t^E!#[o@P!tM-2!tM+Y!#_$,!#=u,!&Pl-S:Z!$'g%Q:X!#_D2!#]3Dg02Oo!tJ$yQ:YO3S:[!#[t&8!#[tF!#[l$!#[d&O4__x4!s4$Oi2P4__x5!s4$P!#3?$!#[p$i2Q4__p!#Vv$QS:\!}+<!#<M&!{#%]f5O2S:^Q1EQ:]f7O2S:!'mk$`f4f2O2f9O!&O[%f4Q:ZO2f5!s7%1aQ1Wf4!sf%`!#oE0!#\BEO!s+$P!#\N-!s+$QS:af0Q4\!#\Z5!$XX-spp+01Dp+01Xp+01\p,5HK176O<!#5Yd!#5Et!#4QW4Q:UO4f4!#4JE4!s<'<!sU24!#4@iD!#3}^!#4c]:W!#t$G!$5{&!#3:bMQ6DQ:Y!~SP:[!s[$M!~C\!~;%!~,/!}}'b!yd99HQ9IQ1Ef8Q1`f!&Y/&!$,k%4!s0%:!#H]$!}MX!}G2cf0Q4[!}G8!}C<4HFR0O;!}Be!#?u%~Q:BQ9[Q4fQ9}!}V_Q:IQ!#F>$!uB-+01D!#FC~!#FC~!#FC=!#;fF!$?{'h!#;:&!|[-S:d!{j+!#FHLe!#FH-!$>T'hO!&`p':fQ!#FM8gf0Q4f!w^u!y[%:3Q:A!s/$0Q:2!wr~!wrT8iQ:G!#4j-!#NsKh!#Ns,lf1O2!#Np9if!#U0&j!%&x$+0!%Kd$X!{^~!{^~!{^]!$,-5f!$,-/!#OZT:!#yy+!w~Kj!|20cf0!,R-'cf1!sw$!x47k!x4$!#Ys%j!x4s!|4&6Q:@!s/$4Q:5!#6ig!z7%k!%4q$+03kp+03Y!z7~!z7~!z7d!#@95!#6YLl!yM5!#>:$!#6N8mf0!#`;+k!wCs!yF&9Q:?!s/$7Q:8!yFi`!#aV%!'>1%2!s5,p+03Z!#\^~!#\^~!#\^>}!#4#V7U!#4#Sn!yX/!$:j$cf!#e\$!yX7o!yX'!wI,!wUx!yb&>Q5|!s/$;Q:=!#4&i!#go+l!#U4$pQ1pO2Q:pp+03W!yc~!yc~!ycAV!#:dW<!ycTq!yc0P!#:]'<!yc9r!yc+:!wGrO4!#y]/!#ya'!#X;%g02e8S:s!#yc%d!#ycT_!s1,`!#yc/a!#yc'::!#ycF:tQ7JO2S:!$IT%:uQ9w!#>8$!#ob,:sQ:tQ7KO2S:v!sO&v!sO>LO2S:w!sO&w!sO>XO2S:x!sO&x!#@H$!sO8YO2S:y!sO&y!sx>ZO2S:z!sO&z!#4A$!sO8aO2S:{!sO&{!z,%2!#zz/!#J;$|eQ:|eg02f=S:}Q:t!#zy%5oQ1BO2S:~Q6P!$NZ%7JQ9wO4S;0Q2DQ!s@0K!s@&1!s@4L!s@&2!s@4XQ:1O4S;3!s@4Y!sZ&4!s@4ZQ7UO4S;5!s@4aQ:<O4S;6Q2EQ:~O1S;7!y11S;8O2S;9eQ;9Q1KQ5|eQ5|eS;:g02gGS;;!zp&e!zpU`!s1,a!zp0b!$b44!'ie$;<!{#G;=Q;7O2S;>eQ;>Q9[g02hQS;?!$/K%d!u%&f!u%Ua!s1,b!u%0c!u%5c!u%%@!u%HAQ6Pg02iZS;BQ2Bg02EOS;CQ!%%_$!#g1$!,q^$S;DO3S;EQ2HO4S;FO4S;GQ1EQ!uV-!su$Q!sp$Q;C!%$n%1I!sh$S;HO3S;I!sf&JO4S;K!{K$Q9[!{v&6bO2S;LQ!'6j1;DO2!$8<$;M!#z=5c!#z=%;NO1S;OQ!#z=';N!s>%P!#9v~!#9v5!#y[,!$H@E!#Vm16aO2!#N2+!#9eH;Q!tz&:J!ut'}f1!sq%!#9f6;R!#[,4F!#>,g;OQ!w5~!w5:d!w5J!w/1;D!#Zv'U!w5RS!w5'!'>U%f!zb-!w57T!#Z\4F!#=sj!$&m'}Q8aQ;A!$o@$;U!xl$S;VO!'?A&;U!ts,O2eg02jaS;WQ;AQ;EO2eQ2Bp-0Q6S!}w'FO3S;Xg02kgS;Y!~C0K!sJ0ZO4Q!so&ZO2!%>},101eQ;GeQ9[Q!~K$!~I-eO2S;!s4$!%E/%;H!~D+\!y^~!y^>!}m_1\!}mV]!}m8!sq$!y^8^!$,4/Z!}h~!}h~6AQ!$+mJ!}h3H!}h\_!w0'P!}h,H!}h>`!$+m/Z!}c}NO2S;a!%Ml$;b!}c,a!tn,O2e!|m'I!}^7JO3S;cQ!}Y;!sE$d!}Y,d!}Y6Ke!#JD%g031?S;e!sq/!#E;$!st$O2S;fQ;FQ2DQ;fQ;JQ2EQ;fO1O3S;gO3S;hO4S;ieQ;ig032IS;jp,2fxQ1sg033VS;kQ7>Q2DQ2BQ2H!s/@EQ2!#@M,S;lQ2DQ1>Q9qO1Q8eQ9q!$wB$!s<5[!s<8b!$/B$!s<&!t$'S;mQ9sQ;8Q;hp+03g!#BvNb!s1,c!#Bv/d!#Bv4d!#A|$n!#Bv8S;oQ6{!#Bw$Q1w!%QT%eQ1yg034eS;pQ7RQ6iO1S;qQ2D!uH$2!&x]$!s4&RQ2:!s4+9n!sK,5dO1S;r!s7-eO1S;s!s7-fO1S;t!s7-gO1S;u!s7-jO1S;v!s7'M!t5'k!s8'b!s8'm!sA42Q77!tu,2Q78!s409!s40:!s40;!uG,k!t/372Q7>!sT0?!s40@!s40A!s40B!s40C!s40D!s40E!s40F!s40G!s40H!s40IO1Q2E!z%%3!s$GS;w!s?;x!s,%yQ2Eg0378S;z!&~L$7aO1S;{Q!#Mw$!#OR'!#OA'!#O0'!#Nw'!#Nf'!#NU';6Q!#N^13JQ:<O!#O73!$8|%!sB9N!s=85d!s=9e!s=9f!s=9g!s=9j!s=9k!s=873!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=%!#Va2!s$cS;|Q2DQ;BQ;E!s/'IQ2EQ;B!#;V$}O3S;~Q2E!#<,%;BO2O1S<0!sK'Q!#<H$!s%%9q!#Zc$<1Q5oO2S<2Q9qO2S<3Q6PQ!s4$!s/$1Q5oQ6P!sV%!%T-$O4!$b0$7b!ut%!sYBNQ1\O4!${+$7[!sYHMQ6a!t4+NO4Q2EQ<3!#50$S<4O3S<5O9S<6Q9YQ5qQ6Mg039FS<7Q6:!$a=$2S<8!t%$!s9+Q!sU$O4S<9O2Q1FQ<8g03:PS<:Q1sQ!#>h$6HQ;lQ;mg03;RS<;Q1w!#=E%!#U\$;oO2Q;hO5Q!$bN&8Q<9O3dQ6Ig03<_S<<Q16f0O1Q16f1O!'XG'6f2O1f1f0!$e]'6Tf3!&#Q$Tf3!%`t$S<=!#DM$!sI,2f1!sI%2f0O2!sc&6f3O1!-ov$!sV%S<>Q<=!sB&4O1!t$$!sB&g03==!%{a%3f0n20!#Bn&12!s-%0i2R2b!$g%$Ri2S2b!$tu$S!s+$GS<?Q!uM4<>pB112R!s+$S!s+$GS<@f0Q1;Q1xQ1MQ1wO1S<A!%3<&wO!%pW&6T!sK%!uO$Q1;Q<AO2O3dO4i2T1!$in$TS<B!-rb$!u/$L!%j~-g03=aS<C!#]x%h!#]xTc!s1,dQ!#B$-e!sL'!#B$+!+C0$<D!#]xF<Eg03>gS<FQ<6O1S<G!x_%EQ2AQ1FQ2BQ!-eR$3?lS<Hg03A5Q9sg03B>O2S<IQ<GO2O2Q2HO3S<J!$aw%!%g4'!'/Z5!v-%CBS<K!#Gm%fQ<EQ<6O4!%nF4!'3j%3!'3j4MQ8aQ!u5$DGS<L!u5&MO2O1g03EJS<NQ<E!sb$g03FRS<O!sJ&PO3!%kw%O!%hc/!%ox/!ws+i!wsUd!s1,e!ws0f!ws5!+FB$!wpGQQ!wc0!w25k!w28Q!w,+gQ<Q!w,:i!w,&g!w,:QQ!vx%Q<NQ<Q!ss&!vf9!%s^@j!t7&h!t736j!s=,O!%pX/f!vf$O!%pX6eO!%pX5g!%pXGh!|3%!+qk$<!-^^-!%pX&!%Re$<!&b|-!%pX&!#O8$<U!%pXAg!%pX,!t1%!st%<U!%pXGl!&baI!zo2k!zoUf!s1,g!zo0h!zo+<R!#NW9<V!zf2W!zfCm!zfBiQ<W!zf:!+M{%3i!zf:W!zf/W!ss&!zf3!vL0l!vLUg!s1,h!vL0i!vL+9K!~1HXQ<Gf1!vI51G!#<O$S<Y!vR&n!s5%Z!vU>jQ<X!vU:!'7A%3!'6{$S<[!vX+1!vX'X!vX/X!sv&!vX1!~8An!t2&l!t2&\!~;4l!~;6!s?$i!~;8i!~;7k!~;?:!%{^$<!&Uw6!+Ib$<!&Uw6j!sA%!&UwBk!~+/!t1$!st%<!&UwG40!~+=S<`!~/0!z[+n!z[Ui!s1,j!z[0k!z[,R!z[FQ<Gf3!zX86!zI%a!uN&1!s5%b!zX>m!uE&o!uEUj!s1,k!uE0l!uE+:!$|ZG<c!|&:!+R,%3!+Qg$S<d!zv+4!|&'c!|&/c!sS%!|&4!vF47!v7%e!vF&!/#H$<f!vF>n!vF%40!vFUk!s1,l!vF0m!#?Y4!+OZ$<g!vUHh!vU94!'9_%3!'9A$S<i!vU+5!vU'h!vU/h!sS%!vU0!#3W?42!t0%40!t0&j!#3W2!s@&!#3W0n!uX%!#3W6m!#3W6o!#>lF40!vQ%!#3K%l!#3f5!+Ns$<m!#3f5n!sA%n!#3fAo!#3f-!t1$!st%<n!#3fG4!yv%o!#3i:p!#3i/!zj29!sc%qQ!sf3!z^/41!z^&3!z^Un!s1,o!z^/40!#?H+k!zOHr!zO:!+UV%4!+U8$S<!sC+f8!zO'r!zO/r!sS%!zO2!ud-2!ud&4!udUo!s1+40!ud01!}D441!#IwKt!up:!';$%4!':b$S<u!up+9!up't!up/t!sS%!up-!}?A6!t-&4!t-&v!}?44!}?542!uS%!}?6!ui$!}?343!}?H4!}?%w!|a%x!}?54!%J~$<y!}?542!sA%z!}?A!tX%!}?'!t1$!st%<z!}?H8!|Z%{!}?;|!#>&0!z,'4!z,&6!z,T4!s1-2!z,03!z,53!z,J!z&:!+Xe%4!+XG$S<}!xz+<Q!%;],47!u<U2!s1,3!u<04!#3%+w!|7H~!{T/~!t}%!{T0!uL3!'<O%4!'<1$S=0!uL+=Q1M!#s]$=1!sH,O3S=2!%J#+!su$!s[3!v%+8!v%U3!s1,4!v%05!x?55!#3FJ=3Q;q!v5'=3!uD%2EQ;z!}$%!v::9!v:&7!sH$!uZ+>Q!v/%!s=%!{R'ef0O1Q=2Q<?Q!#_B&6jQ=!%kP&6i!#_:16j!#_:'=1!#_:%!#_5$!~^'H!sM$iQ1Kg00:0S=4!s7%O2dO3Q=1O3Q7kQ1<Q=1!sV$!u63!+Z9%4!+Ys$S=!u9,@!#4W$!+Z4&i2U1b!xA$Uf1Q6jf0O6!su5:!su&8!su&6!su+?!#5c%!s@%O3g03L:S=7!#6X=!'<C%4!';}$S=8!#6X3!'<?548!w>$!#6X7!'<?649!#6XG!%>e%S=9O3S=:!#6X5!%-s$=;!#6X5!'<B$=<!#6XA9!#6X,!t1%!st%=<!#6XG!'<BEf@Q9[!}H'!xY-!vm&!+_h1@!vR$p+046O3S==!uP-O!uP&6!uP%>!uA3!+_n/S=!+-5,!/9e$}O2S=@!w$0!/Su$=AO1S=BO3S=C!s[222O2S=D!vr1E!sK35O2S=F!x_/S=G!sH08O2S=HQ2;O3S=IO2S=JO2S=K!v|'S=L!uE8UO3S=M!wW$!ti$!tJ%!t'+=HQ2?O3S=N!#:i%=O!sv'P!ww01Gf!&Aq$=Q!x$&!+`~5S=RO2S=SO2S=TO2S=UO2f0Q9[Q==Q=UQ!%QT,f@!%QQ$=VQ1OO3S=W!v20@!%QQ$=X!wy1Y!sK3!t4$Z!vW1!t31VO2S=\Q1]O3S=]O2S=^O2!#3e%!u?%;!/NA%<!s^%f0!t`$!#3<$S=_p+041Q=Vf8Q1L!&q,$Q2CQ1LQ2G!vS'`O6!u\$YQ=^!t&3R!t&2!ty,!t1'ap+03mQ=Xf8Q1R!t1-R!t1-b!t1&[Q=]!t13T!t178!t1,p+03iQ=Zf8Q1T!t--T!t--cO6!s}3V!s}2]!u%,dp+03hQ=\f8Q1V!sy-V!sy-eO6!$Y5%==e!u3$>Q=T!t43_O2Q!uy%gQ2Of8Q1_!sv-_!sv-f!uy&LQ=SQ=?!s2$CQ=Kg03O@S=g!{7$@!#=?/<!#=?T7!s1,8!#=?/9!#=?'=A!#=3Ghg03O^S=iQ;yQ1}!u=$1Q=Bf=Q1}O1S=jQ5q!u'$BO2O6Q=C!#;=&9!x=1!#3v+;!#7x$!wO'!sf'9O2!}X$!#4R%kf0O6i2V1ApB212V!vH$EQ=JQ!vC&D!vC&=hQ!tl%!'Be%1!yR,f=Q22O1S=l!t3&!yl,2S=mO6Q=E!x9'!#9A&!zC5:!tz4!#9n+!u%&!#5x$nf0O6!t|-GQ=I!t|'F!t|45!t|07!t|%5O1S=o!t507O1!vx%G!ty08!ty79!ty-=m!tj&5O2S=p!tj-!ta&H!ta48!ta+Q2:O1S=qf=Q28O1S=r!wm'q!t[$!#6x'=q!#@w+q!t_/2;!tX+!#BS,=qQ2;!&+E&:!#BS1=q!#BS'2;!#BS1!u@$8O2S=s!u@,!}P%i2W2_H!t:$W!w>$PQ=RQ=Mg03Q@S=tQ=O!$V=4!#;<$O2S=uO!&wT,=uO!&wT+!%:Hd!%Ha26!s+$8Q95O3Q:S!%HI3!%:s2=!%|N+>f1!%{Q/=v!%{C_:X!%vv/S=w!%87_!su%!%|&'S=x!suC!%zlD!%yP,:VO8O8S=y!%8WU!%8Q/!%8N6F!%xS%UO3S=z!s6&!#Eq-:^Q:_f9!#>d'000S={!s5/pB!%x7>!s+$Qf0Q8m!%x@;4DO1f;fV!%8=$+020O!$K1$!$KC`2i2X2Hc!us$X!#AC$f:f1g03Q_S=|f1Q2GQ2GQ6If0O5O2i2Y2Hr!sU$Y!s+$0S=}!$m\-i2Z3Hms!t,$Z!s+$Ti2[4__rc!s4$[!s\$Zi2\4Hinv!s4$\!&TW$n211100001012!s/$0!#Qa$Ti2]3Hf!tE%]!sSE^2H!/ht$^!sRC!s+$1!sL'0!sL-122000i2_1e!u-$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!uy%ci2d4Hsc!%y9$di2e4Hsc!'&1$ei2f1!tQ%ff0O1Q2}Q6tO1Q!&v-'^!#F\$2!&u#2!s>&3!&s4+!sP'O2Q6kQ!&uY4`!#L0'!#ub>f!#j;%d!#S:0!&uT+6mQ!&ru2!sV,!#OT/3!tE$a!#OT63aO!#iG5c!#OT>;!#hZ$=~!#LX,!#i8&!,RI$>0!sA-!#i8&b!sA%1!#i8Ac!#OE-!t1$!st%>1!$$~Ghf!&rXT!+Il&S>2!&%7%!%ve'cQ;=O3S>3Q!&mW&!%v>,!%vP'!&k|,6!&k|']O4S>4Q7dO3S>5O3S>6O3S>7O3S>8!&&3+c!&jg1:Q!&jb+!&jK7!,ZW%S>9O1S>:!#;U+>9!s>%;Q!&eZ'82Q!&e'/85Q89Q8FQ>:Q>;!%$'Y!&#:-8XQ!&W^-[O!%}R~!%}R9d!zS$V!%}J<;a!%}B9cQ;=!&Tk$S><!xi&>3Q7SQ>7!vAakQ!&Qg'LO!&Qgr;=!&Qg';=!&Qg,>=!&231!uV%S!uV$>!uV-WQ>6fB!sw1VO2Q>=!&26/!se%W!se$?!se-\Q>5!{#0!&Qm,bO1!s0,f8!&Qm/!sB$B!~L3!&2P,!w9_!&Qm0mO!&QmqbO!&Pj$!&QO+!s8%!&QO5!%zo$>@!%rH+!sc'S>A!#r~$!sC4vO2S>B!&2k$>@Q>A!s+$BQ8;!s/$@!&2k%>@O!&Q9I!wN0Q!&Q9-!+Tu$!&Q9%!&N`$!w>A8yQ8zQ8{Q!&MLC8~Q!&Ig,o!%5x$]!~r~!~rBb!&I_?;A!&I_>!{c%\!{c$C!{c,>4!&;Z-!|J&[O2S>D!s4']O2O3S>E!ss3>4!&;h+>3!&;h7c!&;h%;<Q;<f9!|L&;<!|E,;@!|>r<g!|7k;<!&;Y'!s1$!|%0;<O2S>FQ1c!sN'S>G!{s&!s<+7O2S>H!{l&FQ>G!s+$H!{l$FQ>F!{l'F!{lE!v`$!{^&;<!&;Y2!#;Ej9OQ!&:#0oO1O1S>Ip+03Z!{_~!{_A!$y@$!&:#C;A!&:#>!{g%cO4eQ!&9z$>3O2S>J!&9{-!&8++!sT$!&8f'>8O3O4S>KeQ>KQ!&9q1dQ;AO3S>L!sV'!&9t&>4Q9WO3O3S>M!&920dQ;AQ>MO4S>NeQ>NQ!&9,1g!#fZ$>O!&9,7g!#fZ$>P!#E`0Q!sN6TO2S>R!#FK0S!sN6VO2S>TQ9cO3S>U!sG6_O2S>V!t?1W!&&}$>XO2S>YO2S>Z!%K\$]Q9[Q>QQ>Zp!&8{&>SQ>Yp!&8{&>UQ>Xp+03T!s4$W!&8m%S!&8m9>O!#br-3g!#br%;o!#af0>[!&7a5!vD$Q8aQ>[Q!&7Y%>\!sG0R!sG-!&7Q3>T!sD-!&7:3>VQ!ss$!&7:/>]eQ>]eQ9pQ>[!t~%9sO3S>^eS>_Q>^Q9[Q!&1q$!&1P$!&144cO2S>`!%Sq%cQ:1O2S>aO2S>b!sQ3dO2S>c!sQ&d!&#E$>!s;$!,DH1bp!$OC%2S>f!#=E+e!&1+&>gO2S>h!s[0<DO2S>iQ1cQ<DQ:<O2S>jO2S>k!xi&lO2S>mO2S>nO2S>oO2S>p!&0h@!,u`%S>qO1S>r!#If,q!s>%s!%JCa!%$<+\O!%$<f>rQ!tb]OQ!&']1!tbh!&']'>pQ!&']'!tv`\Q!%wQNH!#[p&1`!%wQo!u9`bQ!%oCJ!u50!%oCt>oQ!%oC'!uH`!%oC8H!{<~!{<JeQ!%lL6H!{Am>bQ>n!s/$`Q>a!t{ahQ!%jO,n!%jO'np+03!#3$~!#3$IjQ!%g00n!tms!vp&eQ>m!s/$cQ>d!zVh!vp%o!%g0'op!'Se$!u%e!tmalQ!%dZ0o!tms!vp&hQ>l!s/$fQ>g!vpi!%dZ%4!,t6%2!s5,p+03^!vz~!vzJnQ!%a|240O1!twx!w+&k!%Bb%>iQ>j!zvjQ<k!%am$<kp+03[!vv~!vvJqQ!%_7,<k!tiq!%_7AQ:sQ<E!%]`$>tO2Q1cQ>t!%[l9<E!%]`$>!%^1%>u!sO>LO2S>!%^1%>v!sO>XO2S>!%^1%>w!%]`9<E!%]`$>!%^1%>x!sx>ZO2S>!%^1%>y!%]`9<E!%]`$>!%^1%>zQ!%]`:>{eQ>{eQ:}Q<EQ;8O2S>|eS>}Q>|Q;:Q;;Q<Q!%YC$>~eS?0Q>~Q9[!%Vi+h!#L+%j!$RYTe!s1,f!$/x-3g!$F933g!$F9J?1Q;FO4S?!v4$!tu-?1Q;JO4S?!#LF$S?!}>$;LQ!%Wp7!'fR$2S?5O1S?6!#IE+?5!s>%7!{yZ;QQ!%UJ6J!{wgS?8Q?6Q!tj]SQ!%S#6JO3S?9!tme!%HE4?1!%S&$?:!%Xp%S?;Q!%HE$?:!%S&/Q;W!x0$!%R},;X!%H7+!xM%!%R\%!s1%!%H%3?2eQ9[Q!xn$!xi$[Q;\!vNa]Q!%Oo1!#:ih!tb`_Q!%MI1!#:Tj!x&6NO2S?<!%S,%!x#'<!%MF3?1!%MF/!%M8-!x#%d!x#,!%M&5?3!%M&$S?=O4Q!%M$'!sa%hO4S?>eQ?>Q!%LO+Q!%LJ@6!%LA1S??Q!%KB1kQ<V!%I|5iQ1yQ!%Iw%lO1S?@Q!%E>'!%Iw1>O1Q!%D]%?A!$SC&Q;{Q;|Q;~Q!%9r,<5O9S?BQ>MQ5qQ!%7B3!s@$O4S?CO!%7B%Q!%7=1!u5%!%784<VO2S?D!%7;2?C!%7;$Q!%3L<Q<CQ<XQ<FQ?BO1S?E!%1a7Q<HQ<IQ?EO!%1M'?F!#\2%2JQ<ZO3S?G!#}{-Q!$y|3?B!$\&'!$yb,!$}<'XQ<L!tR&H!$yj3O!s@&IO!%0tNm!#:HTh!s1,i!#:H/j!#:H4j!#:HKJQ!vv0!vY/!#c#$o!$%\$S?K!vb<kQ?J!vb/!$,p,m!zr&k!$V0$?L!v|4?JQ!vt,?J!sv&!vl9!$/+5!$}N0!us$!$}N'!$zE1!yk,c!uk=<bO3S?M!ub<m!sd$!yF-d!yF5c!uH-!$v~&!uH4!tZ'hQ?E!%&2,!tZ+<YQ<fO3S?N!tZ<n!sd$!tZ-!$u'+!%%^'h!tZ/!$u'%!tZ2!vt7j!vt3!$tk+!$qP1!{9'42!{9Um!s1,n!{90o!{9+>I!{,HOQ?E!$~>,!vd,!$~5&!-D,%S?P!vm;41Q<r!vm0!$qI+!$|I'r!vm/!$qI%!vm4!tQ2!$|@&!,$8%S?Q!tQ<2Q<t!tQ0!$p&+!$zE't!tQ/!$p&%!tQ0!x>7v!x>4!$oj'!$lO1!u10qQ<{O3S?R!u$<5Q<~!u$0!$k$+!$tv'~!u$/!$iV%!u$2!sx-6Q=3!sx/!$hw,!$r~&=3!sx-!$gA&!sx-!ux6!$d#,!ux'8!$c256!tl$O!$:\545!$:\547O!$c2F!1<7$?!,o'$?!+xN5!$Z}%?!+xN5!$[e%?!+xNA!tX%!$:k%!t1%!st%?!+xNG4<!%1e=?WO!$ra78!~X&:!$W/T5!s1,6!~X/47!$mH47!#:kK!#=`/!$d},!$rJ0;!t}U6!s1,7!t}08!t}+?S!tqHY!#;4-Yp+049!zx1!u2%!$jx+!$r0$lO1S?Zp!$k$,S?[!$r02!s[2!$Tq$?@!|7+h!sf%!$pR'S?\!tE1!#=O+4=!$lY%;!#=O%]!t&+>Q!tW%!s@%O!$pX/?[!$pX/mQ?Z!$pX&lO!$pX1m!$U''?Z!$pX=lQ1KQ!$pS%l!$pS$?Z!$VZ'?Z!sQ$!u43?!u4&=!u4&^!u4+!$pS%=!u3+012US?_f1Q6m!$pQ8>!ss&!1<U$S?`!ss+?!#3P%!1<o'!$pL?!+~B%4!+}|$S?a!#4@3!+~>54<!w2$!#4@7!+~>64!+~>G4!+~>%S?bO3S?c!#4@5!+~A$?d!#4@5!+~A$?e!#4@A!+~A-!t1%!st%?e!#4@G!+~A=S?fO!$pO5!xU/!vp&=!vp1@!vU$p+04:O3S?!/H#-!$pO&!1?3$?h!uD3<!vv/S?!0xy,!$pE1!173$?jO1S?kO3S?!%6=,!$p;'!va&!%6=,!$p1'!1A9$?nQ=!-bf%S?o!u{%S?p!td8UO3S?q!vy$!t:$!s}%?nQ=NO2S?rO2S?sO2S?t!sn'u!w90!$o]'A!$o]5?vO2S?wO2S?xO2S?yO2S?z!$o`$?gQ?yQ9[Q!$oH-!$o>'!vh&{!sA-Z!uZ1|Q=]O2S?}O2S?~!$j[/?!$0u$@0Q!$nd$5Q=VQ!$nJ&?{Q?}!sU3RO2S@!$d&5!t:$!~F&@!%1\$Q=XQ!$n3&!tS$!sr3TO2S@3!sr5<!sr/4!#FA$=ZQ!$mw3!17B$S@5Q!$md$lQ=\Q!$mJ,?g!#[M$hQ?x!s_3_O2S@6Q!ty$3kQ2OQ!$m3&?pQ?wQ?iQ=tQ?o!$cB5!+H[$2S@7O1S@8!#ag+@7!s>%9!#ZoX!$cHE5!$cK+:SO3!$cH<!$b~D!$aZD!$bs,!$a1w9!#G#$Bf!|k&@:Q!$`fsH!$`f+`p+024!$`fh!uJ$X!yD$uQ?vQ?q!s2$lQ?sQ!$sL7@!#ADT;!s1,<!#AD/=!#AD+j!#ADF@;Q=iQ?A!$sG+?kQ!$s@'?kO2O6Q?l!#>&&b!}G1!#6q+?!$s@7?bO2Q!$s6$!v<$V!v$$mQ?r!$s12!tV+!$s11<O1Q!$s&1<!|W%<O6Q?m!$q//=O!#4'5>O!$s&8=O1O2Q!$rx2?nQ=N!$rx2!tk,!$rx0;O1Q!$rq1!-]`$6Q?n!th0<!th7=!th-@<Q!$rg>!tP,!$rg->O1S@=Q!$r`'@=!$r`0@=!#C+'@=!tN/2?O!$r`5@=Q2?!$r`&>!#D[1@=!$r`+?!#D[0!$rV4!t&$WQ!$hn0!sG$!$hg%!s+$!$h_%!s+$\!$gVG]!sLH!$hJc!tl$_!s+$`!s+$a!s+$!$h5$!$jk$d!s+$ei2g2T!~P%g!$go&>2O1!$O_,!$b$F!+Ne,6!+Ne'_O4S@>!#f/'3S@?O3S@@O3S@AO3S@BO3S@CQ!$]c1@BQ!$[E1@AQ!$Zp1@@Q!$RE-7^Q@?f0!u3$E!$\B5^!$R%/!tb,f4!$]@+!$Rp+_O2!$]06@>O4eQ!$JpH@CO3O4S@DeQ@D!$Jp%!$J`'@>Q9XO3S@E!$JU5@EO4S@FeQ@FQ!$D}$!#zb$!#zP6?1Q!&R;/!&S$$oO3S@G!&R3$@!s'$IQ!#xs'!-aj2o!#oH%Q!#vq`!&M@~!&M@61oO!&BVX!&M=4!uy+!#=,3MQ!#x|l!#x^-!t@+!#s]+@G!&A}5@HO3!#sh1!&Az'@HO3S@J!#sv'@J!#sv4@IeQ!#sq5!&A_$@HQ;gO3S@KO4S@LeQ@L!#t#=?!}p$M!#sd+@Kp!#sdHnO1S@NQ!#sd72!'Ie'!s9'!&>b'!&>Z'!&>R'!&>J'!&>B'!&>:>[!s/'_!t;,76O1Q!&:q:O3O3!#u41!&0P$@GQ;}O3!#u?/4O9S@OQ@E!#u?7!s@$O4S@P!#u?:!vh%!#u?-?DQ@K!#u4/@P!#u4M@OO1S@Q!#u4>@QO!#u4'@RQ!#t~B@O!#t~D!tD%S!#t~5!s@%TO!#t~H?JQ!u20@RQ!#s1B!tm-!#ro8!te,!#ro&!t]:!#roCop!#roI!u:4!#raA!w%/!#ra7!vy-!#ra%!u:4!tL'hQ@Q!#ra,@RQ!#rSB!tL/!#rS7!tL-!#rS%!tL2!#rSCop!#rS@?OQ@Q!#q%,@RQ!#pjB!u+/!#pj7!u+-!#pj%!u+4!t:+!#pSA!t:/!#pS7!t:-!#pS%!t:0!#pSC!v>$!#pS=@RQ!#pEB!tr/!#pE7!tr-!#pE%!tr2!#pE2!sx-!#pE8!sx,!#pE&!sx-!#pEC!uj$!#pE'!#m,<?!#41/!#kO5?Y!~B/!#i}%!tX0!s`%!#i}2nO1S@Up!#i}-@V!#i}G@N!#Pn$!#ih1!#iN/!t$%!#iN6@V!#iN/oQ@!+bn&6n!#iN2o!#Kq'@U!#iN=n!#iN,n!#iN$@U!#MH+UQ!#hb$o!#hb,!#hH0!wS$!#hH=!#h-0!sT$!#h-'!#dnF!sX$!#dn'!#a%6!#`A'!#`4/!%Or5!1yq4FO3O3S@W!#5_$!#`d4@1Q!#`:+!%Oa4!s_2!#`Q,@3Q!#`#+!%O:4!s_-!sV&!#`1-!%No4!sV,!#`H<!#`;/!%Nb4!tz2!#`R0@8Q!#_{c!%DHH!+Bh$fO2O3!%DU$!'es1@X!#`1o!+<b9=wO6!sa[x!saE!%D'O!tM;!'1e9V!%F$C!+M1-!'>t-W!'Vi&O8S@Y!#c4`i2h4__p!#X3$h!xr99FQ@:!+>='!#cQ%2!#rt,!sA,!$AE%f5O2S@Z!25t$EQ@Zf8!s0$f:Q1`f5!%>a%f<!#d21!s+2S@!'LA4!#dM;!s+$h!#dS$!$WY-HO1O2!#deCfZ!#dg+p+046O=S@\!#OWe!#do6=tQ?t!}au!}$Q!#ii+!yYc!yQ?=zQ!x3UQ!w@p!%Jk'Q=|f1Q@W!%Jf-!sJ$!%J`%!#`m~!#`m~!#`mJ!sp$gf0O1n10212U12001021112_1112G!sN$U!s+$!tL%f!sTK!%IF@!0-B%3!0-B83!0-B$3!0-B53!%#<$O!$$<53!0-B63!0-BG3!0-B+@!&@:6!-u'$@!&@:6!0-B$@!&@:B!0-B-!t1%!st%@!,o3H!0-BGei2i3C4!|3%ii2j3C9!}l%ji2k3C5!s3%ki2l3HKF!s3$li2m2U!%0h$mi2n2UO!s2$ni2o4UPB!%5e$oi2p4UST!t%%pi2q4UST!sB%qi2r3US!s3%ri2s3US!sN%si2t3MOm!s3$!,\{$fi2u3MZ!s9%u!s9'v3_H9!u<$vi2w3HG!%S'$wi2x3_H8!s3$x!{W7!{}/i2y3_H!#4N$y!sSEz3_H6!s3$z!sSE{3_H!'vj${!sSC!sF+0!ss;|3_H!#<L$|!sSE}3_H!#o2$}!sSE~3_H!x|%~!sSD303_H1pB0130!uwD313_H!s3$31!sSC!s+$W!sL?2!sy$23HIN!sy$2i334HOU!sa$33!u1E45Hstrm!sU$4!u3E53HPB!sS$5!sSE63HHD!sS$6!sSE73HPV!sS$7!sSE82HW!sR$8!sRE92HS!sR$9!sRE:3Hsp!sS$:!sS=i3;2R!~Q$3;i3<2Ch!s2$<i3=2Cp!s2$=i3>2Cw!s2$>i3?3Hol!s}$?i3@3Hao!s3$@!weEA4Eout!sT$A!sTEB3Ein!sS$B!ubEC2Lh!sR$C!sRED2L!v5%D!sREE2Lw!sR$E!zwEF2HC!sR$!,6u$~i3G2M!s2$3G!|'G!|~E!sL$!|wDi3H3HR!tY%H!sSC!wNC!s+$W!wtEI2Zi!t@$I!sREJ2Zs!sR$J!tLG3<!v5H=!sLH>!x5C!sL$0i3K2MP!s2$K!w5EL2M!}K%L!x/kM3Hpb!sS$M!syG!#6U@!sy%N3Har!sy$N!sSEO3Hsc!sS$O!sS'1!{^<P4El!,1m$3Pi3Q3Eh!s3%Q!xxER3Ew!sS%R!sS=i3S3HS3!sM$Si3T3HRZ!s3$!#<BD3U2H!#80$U!u>+0!u>;V3Had!sS$Vi3W4Hle!#4,$Wi3X4Hbuf!s4$Xi3Y2H!~s%Yi3Z3P18!s3$Zi3[2P2!s2$[i3\3P19!s3$\!tuE]2P!sR%]!wbE^2P!t?%^!sRE_3HDI!sS$_i3`3!uH'`i3a3!uG'ai3b1X!s1$!&<C$Fi3c2m!#>A$ci3d4reg!wk%do").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x94 (adler32 returned): strm->adler := a0; on to +0xac *)
(* ------------------------------------------------------------------ *)

Lemma rb_c : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x94)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 6%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A].
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* E14c: +0xa8 (crc32 returned): strm->adler := a0; on to +0xac *)
Lemma rb_c2 : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 4%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A].
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xac: next_in += len, total_in += len (UBSan's pointer checks on next_in); on to +0xd0 *)
(* ------------------------------------------------------------------ *)

Lemma ss_ss : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

Definition rb_io (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Lemma rb_d : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 < len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  let M := wbytes (wbytes m (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + len))))
                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + len))) in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xac)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xd0)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (rb_io (ds_strm X) len))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len HDI (P8 & P9 & P19 & P2) P18 Hlen Hbuf Hni Hnl Hti M. subst M. open_di HDI.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16.
  rewrite Ein in Hnl.
  run_gen [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
    20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64)]
    [len; buf; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X)].
  replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm X) + len) with (INP + (cs_next_in (ds_strm X) + len)) in Hms by lia.
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + len) (wrap64 (cs_total_in (ds_strm X) + len))) in Hms
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + len))
                0 8%nat (INP + (cs_next_in (ds_strm X) + len)) HDI
                (zsl_upd_next_in s6u_segs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + len) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 _ _ (rb_io (ds_strm X) len)
                16 8%nat (wrap64 (cs_total_in (ds_strm X) + len)) HDI1
                (zsl_upd_total_in s6u_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + len)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  ex1. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDI2 | rewrite ss_ss; reflexivity]|].
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xd0: a0 = len, the saved registers back, sp += 48, ret *)
(* ------------------------------------------------------------------ *)

Lemma rb_e : forall regs (regs0 : bvmap 5 word) m1 m X buf len (r : word),
  DI m1 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs0 1 = r -> ret_ok r -> 0 <= len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xd0)) : word) m s6u_rom) (mkst R r m s6u_rom)
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 10; 18; 19]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m1 m X buf len r HDI (C1 & C8 & C9 & C18 & C19) (P8 & P9 & P19 & P2) P1 Hret Hlen Hbuf. open_di HDI.
  rewrite P1 in C1.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  run_gen [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 41%nat); (2, EAdd (EVar 33%nat) (ELit (-48)))] 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
    [len; bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); buf].
  ex1. split; [exact Hms|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* a callee that only touches a piece of the callee area keeps DI     *)
(* ------------------------------------------------------------------ *)

Local Abbreviation RZ_agree := (DeflKit6u.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (DeflKit6u.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6u.in_Fd S p zp ds sp K).

Lemma DI_agree_frame : forall m1 m m' X (a n : Z),
  DI m1 m X -> agree_out [(a, n)] m m' -> sp - K <= a -> a + n <= sp - FR -> 0 <= n ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof.
  ltac2:(KReplay.run1z (kr_t_ReadBuf6u ()) [] "#+{hp%1p%2p%3p%4p%5p%6p%7p'2p'3g002iS10g000\S11g001_S12Q!s%1g002DS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g003LQ10Q11Q15!sE%:O1S1;pB1000S1<Q!s%$g003ng005OS1=Q1=g005mS1>p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf5f4f2O<g00ioS1?g00bPS1@g01WcQ!s}$O2S1Ag01YPS1B!s9%f2f1O4g00c0S1CQ1AO1S1DO3f5f4O3g00=WS1Eg00<_S1F!t@+O2S1Gf3O2Q!sC$C\S1Hf4!s7%!sL'2FRO2!sH'>3S1If4O2Q!v5$_iS1Jg0077S1KQ1;f:f0O1g00nSS1LQ!vD%MO3O1Q1JQ!sI'1O1Q!s<%!v^%i201xpB1120f5Q!vMR;f:f8!vM$=<S1Ng00H6S1Og00I8S1Pg0096S1Q!xh21:S1RQ!y&4Q!s;,R!s+'!y7&SO1S1TO1S1UO1!s$,S1VO1S1W!s:/O1S1XQ!tB1!sq$RQ!sO5Y!sO7!s+%V!sR1O1S1Zg00JE!v3>O6S1[!vY1g00KOS1\g00KlS1]!sW$O1!tF$!{]$^O2S1_f;f9O;Q!va$MLS1`!wMP<f;g00NVS1af9!xq$P1S1b!s2&QJS1c!s2&@gS1df9O1O?Q1N!y'$=g00RcS1ef9O1Q1e!tp&O3!sG/T>S1f!sG%f!sG-K!{g$]!s?%!uR'O3O2!zs%!ycQ=f;f:O<f0Q1OQ1PQ1XQ1YQ1ZQ!vr3Q1_f=f;!vN$Q!vIR?f>Q1af<O1Q1b!s,%c!s,%df<!v50Q1e!s?%!v06Q1f!sB%!v'7<!v'9!tyT@f?Q1af=!ty%!s,$c!s,%df=!ty4=!ty>=!ty;=!ty5!w|SAf?f>!w|%!uUQBfAQ1af?!uU%!s,$c!s,%df?!uU4@!uU>@!uU;@!uU5g00d0!ytDCfAf5O<!}F%e6S1g!sY/fC!sR'fAO8!sK%fBS1hQ1P!sB%fAO4!s>%gMS1ifAO1!s5%heS1j!sM'p!sM&Q1?!tT+fC!uS$g00k7S1k!su%g00l<S1l!un&kfCg00mES1mp,1pO1Q1_O3Q19!#86'!sr&0O!#8:&S1n!#8S+E!#8S3!#8N$!zh%!s$'!t9$!un1D!un+B!un$Q!ui%!s=$fB!uB&ifB!ud$Q!u_%D!sV&!u_4D!uD+!sf$Q!uU-DQ!uP5!u6-F!u6F!{,SFfDfC!{,%!uj1F!uj+D!uj/G!uj$E!uj+E!uj/G!sV$E!uj5G!uY+G!uj3G!ujAI!ujH!tl'H!tl$F!tl+F!tl/H!tl$F!tl5H!t[+H!tl3H!tlAJ!tlD!wVSJfHfG!wV%!uH$J!uH$H!uH+I!uH/K!uH$I!uH5K!u7+K!uH3K!uHAM!uHF!tW$J!tW/L!tW$J!tW5L!tF+L!tW3L!tWAN!tWB!vwSNfLfK!vw%ifL!u3/O!u3$M!u35O!tz+O!u33O!u3AQ!u3D!tK'P!tK$N!tK5P!t:+P!tK3P!tKAR!tK@!vVSRfPfO!vV%!u#$R!u#$P!u#5S!tn+S!u#3S!u#AU!u#B!t61T!s}+T!t63T!t6AV!t6>!v5SVfTfS!v5%!tj-V!tY+W!tj3W!tjAY!tj@!sh$X!sy3X!syAZ!sy<!ucSZfXfW!uc%kfZ!tU3[!tUA]!tU>!sf$\!sfA^!sf:!u;S^f\f[!u;'^!tBAa!tB:fR!#HrF`f^!#Hr%!#<A0a!sK'f_!#<A-!s=$f_!#81'_O!#Ak%o5S1o!sH$!t|-QQ13O1g011BS1pg011aS1q!u>$g012@S1rQ1=g03dXS1sf_O1O2O7!t%$!#LB%EIS1tQ1=Q!sE'!uy&!|u1a!xN+a!x_3a!v[Ac!#BEI!x,Qcfaf`!#@76c!vt+a!vt/d!vt$b!vt+b!vt$Q!vo%d!vo4Q1pQ!ve&Q!v`$Q1sfb!v[2Q!vV+b!vV<d!vE+d!vV3d!vVAf!#EuL!uX$e!uX$c!uX+c!uX/e!uXIc!uX<c!uX<e!uG+e!uX3e!uXAg!#F?ugfefd!#Ag,g!v4$e!v4+f!v4/h!v4If!v4<f!v4<h!u{+h!v43h!v4Aj!#FaJifg!uC/i!uCIg!uC<g!uC<i!u2+i!uC3i!uCAk!#G8skfifh!#C?&i!uw/l!uwIj!uw<j!uw<!uf,l!uw3l!uwAn!#GgH!u7$m!u7Ik!u7<k!u7<m!t~+m!u73m!u7Ao!#HGqofmfl!x-%!uk$o!ukIm!uk<n!uk<p!uZ+p!uk3p!ukAr!#I#F!tU1o!tU<q!tD+q!tU3q!tUAs!#I1osfqfp!w@%!u11q!u1<t!tx+t!u13t!u1Av!u1@fc!#^eRvfuQ1afsO1Q1b!s,%c!s,%dfs!#^e'!yh$vg0109S1u!ym;!un%aft!un%r!s5/!yy&!so+3SS1v!so-2!#kS'w!sw$!sz%O1S1x!t#'b!t#1b!t#94ZS1y!t#'wQ!se,c!se1c!se-g015aS1z!sj&0;XS1{!sj%!vW&1SQ1d!sX$6!sV%6mS1|!sV$!sH$!sD'4!sD%87S1}!sA23!sA%9LS1~!wiPwfv!sj'<g01:ZS20!sN$!v{&!v%&!uI&!sQ'5O!#:v/!{9Qxfvfu!#3S,xQ!xdEv!xd1v!wc3yQ!x_,!w^/bfw!xE1w!s`6!x@:!s`0c!s`0z!s`&!x67w!x6&Q!x1%y!wn+w!x1&Q1}!s<2!}U%!x#Qzfy!se'<Q!wz-w!wz%!s,$!u'$!sL'!wz2!uv'z!vX<x!vX1x!vX3z!vX<!s`0c!s`0z!s`&!vX7x!vX1z!vB+x!vX-!s<1!vXW{fz!se'!vX0x!vX%!s,$!u'$!sL'5!{R]|fzfy!{R-|!w4<z!w41z!w43}!w4<{!w41{!w43}!w49{!w41}!vv+{!w4-!s<1!w4W~f}!se'!w40{!w4%!s,$!u'$!sL'5!zd7~!ut<|!ut1|!ut3~!ut9|!ut1~!u^+|!ut-!s<1!utVp+01@f~!sh'!uw0|!uw%!s,$!u-$!sL'5!z'Zp+01Af~f}!z-,!s9$!vY<~!vY1~!vY2p+01B!v\8!uM$!v_0!sR$!vL'!sE'!ve&!sB8!vkZC!tc&!sn+!vq/!s:&Q1b!s0+c!s0+!sX+5!yt0!u_'C!u_<A!u_4C!uC/A!u_1!sB4!u_ZD!tc&!sn+!u_3A!u_+A!u_+A!u_+A!u_,!y\VEp!w1+!yb%!vD'E!vD<C!vD4F!v$/D!vD1!sB4!vDZG!ss$!sn-!vD3D!vD+D!vD+D!vD+D!vD/!u1-G!tm/E!u11!sB4!u1ZH!ss$!sn-!u13E!u1+E!u1+E!u1+E!u1'!xMVIp!vY+!xM%!un'I!uR/G!un1J!sB/H!un]K!ss$!sn-!un3H!un+H!un+H!un+H!un,!th'K!th/I!th]L!ss$!sn-!th3I!th+I!th+I!th+I!th%!wVVMp!v6+!wV%!uM$M!uM/K!uM]Op+01N!sn&L!uM6L!uM+L!uM+L!uM+L!uM'!tJW!yl$O!sp&M!tJ6M!tJ+M!tJ+M!tJ+MO1O5!voVQ!un,!vo%!u/T!sm%!tU&O!u/$1Ng01;eS21!sG$O1Q1N!s}&!s6+Q1?g01=5S22!t4C!t&&PO1O8p+01S!sl%!#TX%!s3$Q1Gp,1K!#TV3p+01T!#Vd@!w+1Q!w++Q!w++Q!w++Q!w+ZU!u,-<!tR%f0Q!v=%T!v=2U!v='Q!v8LS!v8'V!sg%!v8-U!v8?W!#YvA!td-V!tdUT!td'W!sg%!td-V!td?X!td>!wt2U!wt+U!wt+U!wt+U!wtZY!u'-!wt+!v%,X!v%UW!v%'Z!t-$!v%/Y!v%?[!v%?!tRRX!tR'[!tW$!tR/Z!tR?\!tR<!wS2Y!wS+Y!wS+Y!wS+Y!wSZ]!u%-!|I,!uoOZ!uo'!sq$\!uo/]!uo?_!uo=!sg+^!sg?`!sg:!vV2]!vV+]!vV+]!vV+]!vVZ!t%$_!tr$!vV/!u+$`!u+?c!u+I`!u++`!u++`!u++`O1O5f!sZ3a!sZ+a!sZ+a!sZ+a!u`%!#hH1!s_$!#yv%\Q1w!$Ce,2S23!x<&!sX/b!sX-!$D97!#O;%!sM-f!sM2g01>@S24g00F\S25!tp&bO1O1Q!s5%!sW&1S26!t'0Hg01?OS27g01?oS28Q1=g01@OS29!sm/O2O1S2:g01AkS2;!sA/S2<O2Q1HQ27Q!sf$Q!sa%!tA'O2S2=O1S2>Q!s_%!tZ,?O2S2@!t_&EQ1IQ!sr%EQ2>Q2:!#O6&!#G4Yfp+0!tv%c!#k-4!wo$d!vn$!w]=e!w]Ie!w]9Q24Q!wS+e!wS%!wD2!vR3!sO'!w5%AQ!w0+!s<$S2BO2Q!vO2B!vO,A!vO1!uH7f!uHIf!uHFf!uHKf!uH,C!uH,!s<$S2D!uH5D!uH,C!xo`jp+01hp+01g!xo5!v,$h!v,Ii!v,Fi!v,Ki!v,,E!v,,!s<$S2F!v,5F!v,,E!xM>!tw$j!twFj!twKj!tw,G!tw,!s<$S2H!tw5H!tw,G!w|^np+01lp+01k!w|5!u\$l!u\Fm!u\Km!u\,I!u\,!s<$S2J!u\5J!u\,I!wS2!tN/n!tNKn!tN,K!tN,!s<$S2L!tN5L!tN,K!w&[22p+020p+01o!w&'!u3-20!u3J21!u3,M!u3+!s<%S2N!u35N!u3,M!{-4!t/72!t/,O!t/,!s<$S2P!t/5P!t/,O!v:Z6p+024p+023!z>/!tl74!tl'!ti,!s9&!tf3!sE'5!sE&!tr&!sx4!sF&!s&$2!sf66!sfB6!sf,!uqV:p+028p+027!uq%!tK18!tKB9!tK,g01Ce!tMC5flushp,2ra!tZ2,2HHO<!uv$NQ1E!s?&sp!tK$!s0$g00>mS2QQ1wQ1Q!$j&&!s%+!#~T$2RO!zJ&SO1S2TO2S2UO2O2S2V!t'+Q1Ip,1SO2S2W!s5$!$U~%!$jb:2!t5-!$#f'2XO1S2YO1S2Z!tB%!s$/S2[O2Q2UO2S2\O2S2]!tL%g00>QS2^Q1I!#{q'!v~%1H!#|&+23O2S2_Q!u1'`!u1/!#s}'!s^,v!s^0a!s^+b!s^1y!s^3!#mc'!#F7$!#6]'2S2cO2S2d!sp+e!sp1m!sp'S2f!ss'!s:&Q1_O2S2g!us&hO2S2i!sd1{!tV3!s7&!wH32RO1S2jO1S2k!vu'lO2S2m!tf+n!t$/g01E9S2o!z0$!t--!s8+Q2@O2S2p!se+q!sb-0`BS2r!sb,2^!sb$!s8'!#:-%26O2S2sO2S2t!sm+uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|!~;%2VQ2|!}^V?p+02=p+02<!}^$!sn&NQ2]Q2{!swVCp+02Ap+02@!sw%!sn%NQ2`Q2z!swVGp+02Ep+02D!sw%!sn%NQ2bQ2y!swVKp+02Ip+02H!sw%!sn%NQ2eQ2x!swVOp+02Mp+02L!sw%!sn%NQ2iQ2w!swVSp+02Qp+02P!sw%!sn%NQ2nQ2v!swVWp+02Up+02T!sw%!sn%NQ2qQ2u!swV[p+02Yp+02X!sw%qQ2ug01dm!#7Pg!#6H$2FR!#7L&FRp,1KO2O2g03f8!sr&3HWF!#:z+!$26&!$o7'!|y%!$yI'!#80+6O1S2}O2S2~O2S30O2g01lMS31!u4aQ1q!$3]&g01GPS32g01H;S33!sA-!tf&I!u$'O2S34g01HSS35g01I8S36Q1=Q33Q27Q2^g01IWS37!sj$Ig01J9S38Q1=Q1IO2S39!$4z+!uz&!sD&!t-,:O<g01JSS3;!#<Y2]!#<Y$S3<O1S3=!#6J%27Q3<!s>%>Q3;Q2=O1S3?!sD'>O2S3@g01K8S3AQ1wQ2TO2S3B!uQ'wO2S3C!sU'T!uj+2UO2!#YS'000S3D!#7d&!sY$Eg01K`S3Fg01L<S3G!t&%f1O3pB0000i212HapB0121S3HQ3EQ3F!t6'!t'/!sF$IQ!tl&}O2S3JQ!ta,}!ta,~!ta3K!s|&!tL&}!tL,!tF'L!tF1~!tF3MQ1Cg01L`S3N!x{$MLS3OQ!s3'lS3PQ1=!s3$NJS3Q!s3+hS3Rg01OLS3S!s;'P7S3Tg01PVS3UQ3Ug01Q6S3Vg01QVS3W!#Y_$RAS3X!y',Yg01RdS3ZQ!s<&!x{,[O4g01SKS3\O7g01SkQ!t;&Q3VO2S3]g01TMf0f2Q38g00YHS3^g01U?S3_O2Q1KQ!s6%_f0f2O2Q3_O3dg01V!#F_$If1O3O4S3`i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q34f0i257__arith!s<$5i268__sat177!s8$6i27!s8'8!s8$7i28!s8'9!s8$8i29!s8&80!s8$9i2:5cstr!s5%:i2;4cstr!s4$;O4Q32Q33!|Z,p!s%7xO1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3g!yp&!#4>&!#E%$4O1S3hO1S3iO2S3jQ35Q!~E1Q37!~#5:Q3gQ3i!~0&!sb%kO<Q3=Q3>Q3?Q3@Q3BQ3DQ3HQ3IQ3JQ3KQ3LQ!zA$!z/$Q!z7&Q!z2&Q!z,&Q3R!xf,TQ!yq$Q3VQ!yg$Q3[Q!yR+!tE%lO4Q3\O7Q3]Q3`!x@%!x4%!x''jf!vy%5!wl%!w`%!wT%!wH%!w?%!w7'O@g01nNS3mg01WGS3nQ1AQ1qg01oV!#6X$1S!#6e&!#7,,O6S3oQ!%8l&Q1IQ1IO4S3pO4S3qQ!sm&!vh&3oQ3pO4O2Q!#8+f3c!y<'qQ3c!#7p-2XO1S3rO2S3s!xJ:qQ1IQ39!sk$r!x@'!sX$tO<Q!#7@4^!#7@&uO1S3v!#7@,u!s>%w!xo~Q3Y!xo-!tt$x!xoDs!xoQ!vj&3cQ!|C'3r!z'&y!vb9!vY&t!{|'!{q$vQ!v$~1=Q3x!v$$!{fEy!{fSQ3mQ!zp+3c!zk,g02aAS3z!$m]Ep+02`p+02_O;S3{Q1!%5_Rp+02b!sl$!#iB$2_!#nl&!s0%c!s0+d!s0&O?S3|!t7$!#8>$e!sH+!%3H8!sE+!%3K5!sB+!%3N0S3}O2Q3z!$l41!uc%!uG'!sa$!$l:+!sC,!s?$4S3~!sB$i!t2+N!$@A'2`!$\MG!ug'2S40O7S41!uM-t!sI4!$Xz$S4!us%!$X}+!t>$O3S4!$5B$k!tw+Q1lO3S45!s=-!$Y40S46!#tX42b!#tX9S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2g03gHQ1@Q1A!#6@'p+02^p+02]O4Q1DO3S4>p+02a!w45p+02Jp+02[!sa$!#YH%Sf0!}u$f0!#XA%g03h]S4?O2S4@!#I+%iiS4A!tH6!zz&!tH%f!vf$B!#5c5!#sB%S4CO1!#5`+4CO1O2!~[Ap-0!t<%!s%4@Q3Ng02L>S4Dg02LjS4EQ1=g02MSS4FQ1=Q3eO2S4GQ!s?$Q!s:&bO2S4H!s:1aO2S4I!s4&!#I`'S4JO3O3O3g02N<S4KO2!tE%Q4D!sf1dO2S4L!s:1cO2S4M!s:'I!sC01xO2S4N!s4'qO2S4OO3S4PO3S4QO3O3Q!t=%!#5Q$O3O3S4R!#5X&g022MS4S!sw$!s+-!#5o%f4!s6%g022kS4TQ1=f6O2S4Uf7!sJ'O4O4f2!s4,f1!sp85!s627Q!su%!zi$VO4S4WO4f3!s|/!#7=&g023IS4X!#7B6g02NhS4Y!sB:Q9S4Z!#7z8!#89=g023mS4!{C%4O2S4\g02PRS4]Q!s<&RQ2j!xH%^!#8^'!#93>4^Q3Zg02OLS4_!s7$\!sq&2XO2S4!~v$a!sq&O7g03k2!su7O5S4bO7S4cQ1LQ3UO1Q!v79Q!unV!uS'!#^\$XO1S4d!u[%eQ4]Q!uaOQ!u\&e!#>y%2[O2S4fO3S4g!u\+!u9DY!u9V_!x/%OoS4h!uJ-!#fA%2S4i!u]-!s9&jO3S4kQ!s-%l!ub$e!ubIg!sS$k!uIL!stAa!st$!u,%!tu+3O2S4mO3!t2&S4n!t3ak!t3$\!su+o!su`!#DN$4m!su+p!su'g02Q]S4q!sc7f9O6O8O8O8S4r!s/%!#B-:i2<4__x1pB012<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x7!s4$Bi2C4__p!t0%C!#8v:g01dSS4s!#;5$f3f6!#;3$6Q1Hf3f4O2S4t!#;'$2J\S4uO2S4v!sT&6!#5>$wQ2^f7Q1Hf6!{x&xO2O2Q4s!#hy&F!%]1$S4y!s,%z!s_%{!sF%f7!s]$Q4y!#r+$!s:$!t&&|Q1Ff5f!#Am$4}!sC$Ff6f5O2!sG%~!#Kl$f5O2S50f=!#X;-!#XA%51!s;5pB112<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q4uf9!#B_&gp+02h!#EA0f7f8f;p+02cp+02dp,4HFR0O>!#G]Li2D3Hin!wy$DQ1JQ4BO1ei2E2Hx!s;$E!s+$0g03kVS52Q4>p,1SQ4?O3e!#?>5_!#?>%53O1S54!#?A+5!#3%$55!#?DH!#K#1!#;&$!sg$6!#K+'!#7Wm3Y!~'$!}4+57Q!}#:3O6S58!#4O,57!}&=!|z%!{v%S59!uS'!#ei%f0O2f!#oe&If1!#^4/!y@%CS5:f0Q2\p,1SfTO3!xHMS5;Q54Q!w79A!#f:&7O1S5<O2S5=!#`\+5<!#`\+QQ1w!s7$S5>!#`g15?!#`g/5<!#`g35@!#`g/!sh0!sF$A!xjF!x`\58!#;%EQ4mQ4fO3S5BQ4]g02WnS5C!y&$!#`w$wO2S5DQ11Q2SO1O3S5E!#:D4!t6@!t$$Q!s{%5DQ18O3S5F!sk'!ySH!yP+f!#H|$Hf0Q!#zY'!#4p'1!#5c$5G!w03<!#3Y'2W!y`$V!y`Ci2F!#`}&1!s8$Fi2G!s8'!tu%G!z+1HQ1EQ4@!tI$eO;Q3zQ3~Q4=g03laQ!#Lq3!#Lm&F!#Lm'!#L=7!sJ$^!#M_&5!|B$S5J!#4$5a!#4$&KO1S5L!#4$,K!s>%M!#W{B!#LC;!#J|,!#Jq'!#Jf'!#L#'NQ!#Kd&!#JJ'!sc2G!sc4IQ4O!sX0!#J|+!#5R+S!sQ$!s+%TQ1=f4O2S5Nf2Q4UO4S5O!#JI+!sE$5O2S5Pf3Q4V!#Iu-!#DLQ!#Fv]SO2S5QQ4]Q4j!#D,Hj!#Fi+5Q!#IG&RO2S5RO3S5S!}$,4b!#Fn}!#Db&`Q4\O3S5T!s-$!#8i/!~IHT!#FFh5S!#FF,`Q4i!#F;'!s}aT!ts$Q!srg!#F5%i!sr2g02J8!ymm!#7O&!#q2+!$1q'!%v`'S5UO2!ws&!z4U!t'0!%x#-!s%/2Q2YO1S5!%vk3O1S5WO2!we+O7!#He&!#H`>!#8/,=!#HH$!#H@$!#H8$!#H0$!#H$$Q!#4J7!#Gj'5f!#{L$f1Q1Hf5f6O2S5X!#G8$u!#G=15!#3D$Yf4!#?c+5GQ5Y!#9>,7f8O2S5Z!#Fw$4!s@+Ff7f6O2f8!#>]&!t8%[!#@`&Hf5Q5UO2!#II/5Q!v9$!t[%!#G=7!#GO[f0p+02f!#GE$!#G@08p,1Sf7f:p!#ee&c!#GD&<!#;@@!#:t-!#G$-Q5;Q5HO:Q3~eQ3z!#d6,4<p+02BQ3zQ41Q4;g01CI!wg$2!wp$!#dR&b!#dR;f0!#dQ/`!#:O$\O7i2H1z!tN$Hp+02>!#ho$1]O6!s},a!#eQ?40O7g03n>Q1PQ5I!v,+!s\A5\p+02\!ta$!xJ%!sS&!#by-!sh-\!sk,_O2S5]!x`'!#=j6!#>D$!#c%-5^!#=g5c!#=g&_O1S5`!#=g,!#gF$5a!#c/Z=Q!#`H+Q!#`C4!#_G08Q4VO4S5bf4!#`',!#`7T8!#=4%!|i$cO4S5dO4S5ef3!se'Uf8!#`E-!#=PE!#]S~!#5X$SO1S5f!w6%g!#]SY5gg03oLS5h!v-$[Q5!#\?,2YO2S5i!#6|&^O2S5jO3S5kO3!#6N,!#>1wlQ4]Q5g!uGI!uA&Q5k!#9[%!#]CL!#\XD!#\'D!#[V+!#QP::!#[Q'5l!#9oji2I4__x8!s4$I!s+$C!|f@!#Zu+7!#3/$7Q!#Zl$Q4uO2S5m!sF&!#9Y%nQ2^f8!#Z0$!#3K-\f6!xz&oO!$T9&!#:d$4z!s`%p!#9h%8Q1\f7!sS&q!#Zr+4}Q4~Q50f>!#9X4S5r!#9m^!s+$I!#Mi'4uf9!#5a,!#vw&p+02hp+02i!#ZS:dp+02e!#:5&?!#:5QDQ1JQ5^O1S5se!#:G02Q5!$I3+Q5]!#ZI8`!#6^&tO1S5u!#6^,t!s>%v!$/7~3[Q4]Q3[!}3+!#~D91E!$1q/3O1O2!#~VNQ1EQ2!$2$'!sl/eQ5uQ!u[D59Q!#Yy$!%aE+fE!#Y~N!t4<5=Q5?Q5@Q!#XT8!#^C5!#8u$TQ1=f2O2f!w8+!#8xE!#8V8!#3P94O6!#H_I!#7p%jQ!#7Z$w!#5q$!#XpS!sv23[Q5w!#Rs$]Q!#XxP=!#4R3Nf!#FU&0Q1\f1Q1^O2!#Y04!#4+02!sL&O2!#YA8=!~\+2f!$FR,!y8+GO4!y8FF!s+$!#Y>/f0O?i2J5Hpend!s9$JQ3zQ43Q4:p+01]!s4$4Q49g03oo!$%J/!#YT%+02:g041=Q4>Q1[!s@1[Q1=Q5Jg042L!$-H=f1Q5LQ!#Y%Bp-0!s%/Q!#8d:1=!#}<8!$=[$3gO1S5x!#3z$y!#Xq,N!#Xf'S5z!#}~9gO2S5{!s:%g043Y!s-%4!#EE$^O2Q4GO3S5|!#ZM,Q!#Yh,S5}!t$3!tR,!t1%fO2!tc-J!sc0~!sc&!s/+!tn25xO2S60!#\+3H!uT&!so'61!sf&!s/b!vF+!uM+!s/,z!s/N!t^l!v?4!t:0!#^++O3O3S62!s1'!s$S!#IDC4Vf9!#6,+S63!#ID1!#_K49O2S64f5!sM-9!$'2/!t;75c!t515!s5/!#I`-!sL06!#`5~!#`5<R!&V`$2S67Q4]!#Zc,!scAi!#IP+67!#JL+3h!sr%8O3S69O!#`?~!#`?4m!$#Z$6:!s-&;Q!$,9'4dO2S6<!#I[M6<Q5kO3S6=Q4]Q6:!#KK~Q!ty&\!tnN4\!#np$6>!tnS!#upV[Q4]Q5!y2+!#>q9;O6S6?!#b'a69!#cv,m!yq'6O2S6@!#d%h6:!vQ$7!srg!#d%$6@!srg!z7&@!#ch32Q!#bL+S6AO2S6B!#ck2!tG+!#3$l!vF%!~p+S6C!~sHm!~U-!#4]m\!#4MS6>!tXE!{/9<O6S6D!s[R=O6S6E!s[R>O6S6F!w|p<!vGU=!vG-!tv9?O6S6GO7!s$-8!s$1!#Vfd!#V^$i2K4__x9!s4$K!#I@$i2L4__p!$3o$Li2M4__p!$3o$Mi2N4__p!t6%Ni2O4__p!$3o$O!#ErM!#W['7f2!#W[$2Q5Z!#W[+6H!#j`/1f2O2S6I!s,%Jf5!#Jd'5Q5oO2Q6IO!$3S22f3O2S6K!s,%L!sZ02[O2Q6K!#KT$!$jZ-f8O2f<!sP+;f<O2S6M!$4K$:!#L+'F!#l`$!sD%N!#k_%!s],=Q6A!#kz%!u_'Q1Ff8f9O2f:O2S6OQ2^f:f8!u++!v'$;f:!v'%:!tK$!tu$!sH&fBQ4sfCQ4sfD!sW,<!st%P!sZ+<Q1\f=!#M`'O2f!%4U,!$+z0!#m-p!#Z?,K!#Ng$!s+$L!s+$M!s+$N!s+$Of0!v3-!$z=%!#oE%f8Q2mO!xR$Q!sH&!$yW'f8O2S6R!sL&pO2!x'/y!sm4d!sm%S!sH'v!sH4a!sH%T!sH'u!sH4_!sH%UQ3!#o[0FR!#Q65p,1Sf8!#\a%spf7f9f:!#\c$!#or/p,5HK176OF!#QdE!$Xw&!#aC$!#\[%O6O6Q3zQ45Q48Q19!u7%!$Q'$1ZMS6VQ18f0O2S6W!#s<$6W!%&g'l!xw&+02Yf1p+028f1f0!y3%!#]g,45e!t2$6Q47!t2+!#]w+!t$-2g!sw24!sw96e!$Tv$!sP-3!sP7!#kN$!s$,Q3{!tY$3|Q3}g044k!$cK`!wX+!#TP$!$[8J!$/u%Op!#U$/6;p!$\JA!$/Q+!#U7y!#TV4!#R['!#TT&Q!#T:+!#Rm-O!#O3,!#Rq$X!#P[&X!#PR2!t'54L!#V,/6Y!sb3!s/,Y!s/4!sJ=!#Rn+!t[5!#SUOY!s/c!#Ryw65f4Q4V!#t}?!sP&!#R[/!#Rs/3Q!#Qv~!#Qv76@!#QfZ@Q67O3S6Z!#A+,b!#O?~5!tsJ!#sd$i!#uq/5fO2S6[Q5jO3O3S6\!#QE~!#QE0`!u+N4`!#QE%]!#QE~!#QE/6!#mM'!#Q&dZ!#Q&0\O3S6^O!#O:e!#Pz%!#P-g!$5}%!$V''6_!#P}e4\Q!#P[j!#P-H!vv+!#P-q`!#Qc1`!t[H]!t[D!#On<!#OS<!#O8p5i!#O8T\!uN,!#Nu~!#Nu+!s+$!#Nm%!s+$L!s+$M!s+$N!s+$!#NMN!#N,'6Jf6!$YT+Q5q!#Mr26L!sG'4x!#MX89!#MX+!#MO&7!sM$!#M?'9!t0+:!#M?2!#M/%!#MD$;O!$#l+NQ!#LT/!#M0C=!#Ma/=Q1\f>!#M,~!#M,i!#Lf$!#LU&!%GG0!%OI3h!$#4$!s&$!v+%6SQ6TQ!#Kx1!#Ks9!$<c+!#Kxv:!#II-Q19Q4AQ5I!#JV$!wk'!#HN$!#Ku$1O2S6a!#Js%aQ1Hp!$uo+!xX&u!$xP/df2O!$xP&f0!sw,a!sw&2O2S6b!sw&b!sw&!$:e%!xq%tf3Q5`Q!$:2BQ!#HG:!#s~+MQ4P!$PO:!$Pz'!$tk'J!$POK!$P5,5P!$s#8!#>#Q!#7NH!#?K'5QO3S6c!#?EK!#=3@cQ4]Q!#>#n!#Aj+!srB!#=R-!#<<_;!v%+!#7xfQ!yq6NQ1Ef4!#^T+1Hf4f!&;E'EQ5X!#^O$!$IY'6Kf6O2Q!$II+F!sW%S6d!$IK-Q6d!sm'!#5,^!$I6$!$5{'FR!|}&:O2!#3P,p!$6%3:!#3BM!#Ue%f0O1Q4u!~W3ff4!~W-n010!s#%i2P1H!s`$Pf0O1n20!sA'2110!s3&!#4D/!%Ksgx!%:m+1xO2Q3C!%:ZA1xQ1w!%J~&wO2S6eO<!$fu<!%:'p5D!#@e'!%7%:C!%9xW1x!%9x'1w!%9x$6f!v$:!uw$6e!%9x-!uu~!uu%5DQ!%9xG6f!%9x_1x!%Ae,!~,'!#b:+!$NH'!#:t$Q5^!#9xF!$M+U5N!#V^-S6g!$L`A4Vf8Q5cO4!$%i$U!$L9~!$L9GRQ!%&^%6hQ4!$L1W6h!#U0%5DQ5RO3S6iO3S6j!#:kK!#TzV!$Kf$6h!t|H6j!uQ$!$K[5!$J+l!s+$!$I|E!$I\$!$IS3wf6!#E3'4sQ!$I9/Q1w!#IP%!$I6%!$HqlS6k!$Ht'!&hD'e!$HtF:p!$Hte!$Hl9!%lr,3ei2Q3A0!w\%Q!%M0ha!%M0,!#G1%!%]z%!%pS'6lO2S6m!%M5BaQ6l!#9Y%!sX%n!#9Y~!#9Y0!$&,$!tE%o!#6mCm!%L^Xa!#9d'6l!#9d%p!%L^9!v&$6n!#9d~!#9d36o!#9dIp!%L^`a!#9d7v!#9d3a!#9d~!#9d%!#9O08!#9O-!#K~,S6q!#if,!$_1$!#9d~!#9dG5VO2S6r!#9_ZrQ!#9Q$s!#9Q~!#9Q&r!#9QHs!#9Q~!#9Q4Q!#7W,v!#7W~!#7WOv!#7W0R3A0!u\%R!#7Whb!#7W,b!#7W+^O2S6t!#7JBbQ1^!#I}&!sX$u!#I}~!#I}1j!#4HCt!#7?Xb!#I}+^!#7?%v!#7?9!uw$6u!#I}~!#I}4j!#7?Iv!#7?`b!#7?7y!#7?3d!#7?z!#Ih34Uf5Q5d!#y4$q!#6p~!#6pF2ZO2S6w!#6pZw!#IQ+!sv%3hO2!#wX$x!#7'~!#7'&w!#7'Hx!#7'~!#7'@!&2^'f!#7'~!#7'F!tX'2cO3ei2S3A0!$_O$S!#7'hd!#7',d!#G\/SO1S6yO2S6z!#73BdQ6y!#GW&!sX${!#GW~!#GW7!tE$|!#4GCz!#7>Xd!#GW+y!#7>%}!#7>9!v&$6{!#GW~!#GW4|!#7>I}!#7>`d!#7>7{!#7>3m!#7>f!#7;E!s+$!#GZ&7Q4UO4f5Q!%`^<!#Z&~!#Z&=!%#5%6~!#7WZ~!%]b&lO2O3S70!#7L~!#7L&~!tvH70!#7L:!%YUB!#7LQ!#Yv<!%X:$!%X10l!#Yl+!%Wi-l!#Ye,!%Vpl!'+_+!#8tQ!%VuM!#8t@!&DV&2lO3ei2T3A0!sv%T!#8thf!#8t,f!#8t/5O1S71O2S72!#8tBfQ7!&8$&!sX%3!#8t~!#8t6!tE%4!#5}B72!#8tXf!#8t'71!#8t$75!#8t9!v&$73!#8t~!#8t374!#8tH75!#8t`f!#8t6!&JM'!#8u,t!#YN~!#8m24Q5b!$C~9!%9I-!sZ08!#9I$!%9[~!%9[RRQ1TO!{,$6!#9DY76!#Jd&k!#9D$7!#9D~!#9D%76!#9DH7!#lB~!#lBV1Ef6!$W;+4|!#9L05Z!#l+t!#9K&2s!|C,!#KE~!#KE>!&U;+2sO3ei2U3A0!sk%U!#9Phe!#9P,e!#9P-2RO1S78O2S79!#9PBeQ78!#9P&!sX$:!#9P~!#9P7!tE$;!#6YC9!#9PXe!#9P+8!#9P%<!#9P9!v&$7:!#9P~!#9P4;!#9PI<!#9P`e!#9P7o!#9P4p!#9Pi1!#k{F!#[h'9Q5c!%%kA!#9P&!%LZ29Q64!#~}&!s?$63!sn1!#9m~!#9mEUO2S7=!#9hZ!$x='8!#:e+!%%t$O3O3S7>!#9x~!#9x&=!#9xH>!#L>;!t`:!%Kqp6?O!$Kw~!#;:A1!%KW/!#;=+!%KW+!sC&8f9!sC%9!$$^$!#;_$O!%K:,!$K,+9Q5ZO!%K,4?!$;O=!#<1`K!#<71!$I;+?Q2>!#<:R@!#4`L!#<:@!&k3-3ei2V3A0!sq%Vp+02WOOp+02NO4O4i2W3A0!tB%Wi2X3A0!%s[$Xi2Y4Wlbs!s4$Yi2Z3HK!$J8$Zi2[3HI!$Q5$[i2\4HOUT!s4$\!$lX$!$=',12!s/&!sF$Pi2]5Hstrm!s5$]!sU+1!sU;^3HP!yr%^!sSE_3HHD!s3$_!sSE`3HPV!s3$`!sSEa2HW!s2$a!sREb2HS!s2$b!sREc3Hsp!s3$c!sS?2!sS$d3Hol!sS$di2e3Hao!s3$e!w;Ef4Eout!s4$f!sTEg3E!&,N%g!u8Eh2Lh!s2$h!sREi2L!uc%i!sREj2Lw!s2$j!v7Ek2H!$Xm$ki2l3HGR!s3$li2m2MF!s2$m!t?En3HAG!s3$n!sSEo3HR!z$%o!sSEp3HR!tn%p!sSC!wcEq2Z!xe%q!sREr2Zi!s2$r!sREs2Zs!s2$s!sREt2C!xb%t!usEu2C!xb%u!sREv2C!xb%v!xbEw3_H!%-'$wi2x4Epb!|%%x!t5Ey3_H!$KC$y!sSEz3_H!&;>$z!sSE{3_H!s3%{!sSE|2_!$L7$|!sR'1!ud<}4HGR!s`%}i2~2MP!s2$~!t4D302MSpB0130!sRE14Hag!|?$31!sTC!s+$J!szE25Hlen!yq$32!sUE33Har!sS$3!sSE43Hsc!sS$4!vaD353HS!yG$35i362HR!s2$6!{TD372HB!sR$7!t3+0!t3;83Hg!u5%8i392Hn!s2$9i3:3Ha!y]$3:i3;3Ha!t,$3;i3<3Hag!s3$<i3=3HDI!s3$=i3>1!se%>i3?1a!s1$?i3@1X!s1$@i3A2m'!s2$Ai3B1m!s1$Bi3C2m!t9%Co").
Qed.

(* ------------------------------------------------------------------ *)
(* adler32(strm->adler, buf, len) from read_buf (its frame is SP - 176 .. SP - 48) *)
(* ------------------------------------------------------------------ *)

Lemma rb_adl : forall regs m1 m X buf len adler (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP - 48 <= buf) -> adler_canon adler ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word) -> getr regs 10 = zw adler -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0x94)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ agree_out [(SP - 176, 128)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len adler d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hcan P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  destruct (ADLER m regs adler buf d (SP - 48) ((waddr! (AddrU.f_read_buf + 0x94)) : word) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold ADLER_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold ADLER_FR6U in Hag. replace (SP - 48 - 128) with (SP - 176) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 176) 128 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler buf d Hcan) by lia. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* E14c: crc32(strm->adler, buf, len) from read_buf (crc32_z's frame is SP - 160 .. SP - 48; the contract from the DKH's
   rom_local6u,          ) *)
Lemma rb_crc : forall regs m1 m X buf len crc (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 160 \/ SP - 48 <= buf) -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word) -> getr regs 10 = zw crc -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ agree_out [(SP - 160, 112)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len crc d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hc P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  destruct (Crc6u.crc32_run6u_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs crc buf d (SP - 48)
              ((waddr! (AddrU.f_read_buf + 0xa8)) : word) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold Crc6u.CRC_FR6U in Hag. replace (SP - 48 - 112) with (SP - 160) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 160) 112 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* from memcpy's return to read_buf's: the checksum, next_in / total_in, the epilogue *)
(* ------------------------------------------------------------------ *)

Lemma RBS_write_other : forall m regs0 (b : Z) bs,
  RBS m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 40) ->
  40 <= SP <= 2 ^ 63 -> RBS (wbytes m (zw b) bs) regs0.
Proof.
  intros m regs0 b bs (C1 & C8 & C9 & C18 & C19) Hb0 Hb1 Hd Hsp. unfold RBS.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma RBS_agree : forall F m m' regs0,
  RBS m regs0 -> agree_out F m m' -> disj_franges F (SP - 40) 40 -> 40 <= SP <= 2 ^ 63 -> RBS m' regs0.
Proof.
  intros F m m' regs0 (C1 & C8 & C9 & C18 & C19) Hag Hd Hsp. unfold RBS.
  repeat split; (eapply (cell_agree_out s6u_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

Definition RB_CLOB6u : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

(* the z_stream after the checksum and the next_in / total_in moves *)
Definition rb_tcs (st : cstrm) (wrap len : Z) (bs : list byte) : cstrm :=
  rb_io (if wrap =? 1 then cset_adler st (adler32_upd (cs_adler st) (bZ bs))
         else if wrap =? 2 then cset_adler st (crc32_upd (cs_adler st) (bZ bs)) else st) len.

Lemma rb_tail : forall regs (regs0 : bvmap 5 word) m0 m X buf len (bs : list byte) (r : word),
  DI m0 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs 18 = zw len -> getr regs0 1 = r -> ret_ok r ->
  rdn s6u_segs m (zw buf) (length bs) = Some bs -> cells s6u_segs m buf 1 1 len (fun i => bnth bs (Z.to_nat i)) ->
  Z.of_nat (length bs) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP <= buf) -> (buf + len <= strm \/ strm + 112 <= buf) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R r M s6u_rom)
    /\ DI m0 M (set_strm X (rb_tcs (ds_strm X) (ds_wrap X) len bs))
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ cells s6u_segs M buf 1 1 len (fun i => bnth bs (Z.to_nat i))
    /\ (forall x, m x <> None -> M x <> None)
    /\ (forall r' : reg, reg_in r' RB_CLOB6u = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m0 m X buf len bs r HDI HRS HRG P18 P1 Hret Hrd Hcl Hlb Hlen Hb1 Hb2 Hbf Hbs Hw Hcan Had Hni Hnl Hti.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & _ & Hstrm & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 6%nat A06.
  assert (Hbuf : 0 <= buf < 2 ^ 63) by lia.
  destruct (rb_b regs m0 m X buf len HDI HRG P18 Hw Hbuf Hlen Had) as (R1 & Hms1 & HR1 & R118 & Hadl & Hcrc & Hfr1).
  unfold rbb_pc in Hms1. unfold rb_tcs.
  destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
  - destruct (Hadl W1) as (A10 & A11 & A12 & A1).
    destruct (rb_adl R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) (Hcan W1)
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= adler32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { pose proof (adler32_model_canon (cs_adler (ds_strm X)) (bZ bs)) as ((Hn0 & Hn1) & _ & _). unfold adler32_upd. lia. }
    destruct (rb_c R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - (* E14c: wrap 2, crc32 *)
    destruct (Hcrc W2) as (A10 & A11 & A12 & A1).
    destruct (rb_crc R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) Had
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= crc32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { assert (Hb : forall b, In b (bZ bs) -> 0 <= b < 256).
      { intros b Hb. try unfold bZ in Hb. apply in_map_iff in Hb as (x & <- & _).
        pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia. }
      pose proof (crc32_upd_range (cs_adler (ds_strm X)) (bZ bs) Hb). lia. }
    destruct (rb_c2 R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (rb_d R1 m0 m X buf len HDI HR1 R118 Hlen Hbuf Hni Hnl Hti) as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            exact HRS);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 2 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            exact Hcl)
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI4|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, strm->next_out, size): the whole call                *)
(* ------------------------------------------------------------------ *)

(* the z_stream read_buf leaves behind, without the bytes it copied (read_buf's caller emits them and moves
   next_out / avail_out / total_out) *)
Definition rbx_cs (st : cstrm) (wrap n : Z) : cstrm :=
  let bytes := arr_slice (cs_input st) (cs_next_in st) n in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  rb_io (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
         else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n.

Lemma call_rbo : forall regs m1 m X size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> rb_n X size <= cs_avail_out (ds_strm X) -> 0 < cs_avail_out (ds_strm X) ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let n := rb_n X size in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ getr R 10 = zw n /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r)
    /\ (n = 0 -> DI m1 M X)
    /\ (n <> 0 -> exists M0,
          DI M0 M (set_strm X (rbx_cs (ds_strm X) (ds_wrap X) n))
          /\ agree_out (DeflKit6u.GDo S p zp ds sp K FR (cs_emit (ds_strm X) bytes)) m1 M0
          /\ cells s6u_segs M (OUTB + olen) 1 1 n
               (fun i => bnth (fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
Proof.
  intros regs m1 m X size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hnao Hao1 Hni Hnl Hw Hcan Had Hti Hib n olen bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67. apartF 7%nat 8%nat A78. pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  assert (Hbuf : 0 <= OUTB + olen < 2 ^ 63) by (subst olen; lia).
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (OUTB + olen) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - (* nothing to read: straight to the epilogue *)
    rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (OUTB + olen) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros _; exact HDIa | intros Hc; exfalso; exact (Hc N0)].
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & HAGa & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
    destruct (MEMCPY MA R1 (OUTB + olen) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M7; subst olen; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    set (M0 := wbytes MA (zw (OUTB + olen)) bs) in *.
    pose proof (DeflKit6u.DI_out_self ROM mem S p zp ds flush ra sp K FR HH m1 MA _ bs HDIa
                  ltac:(rewrite Hlb; cbn; lia)) as HDI0.
    fold M0 in HDI0.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (OUTB + olen) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (OUTB + olen)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (OUTB + olen))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (OUTB + olen) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs M0 M0 _ (OUTB + olen) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(subst olen; lia) ltac:(subst olen; lia) ltac:(subst olen; lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
      rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros Hc; exfalso; exact (N0 Hc)|].
    intros _. exists M0.
    assert (EbZ : bZ bs = bytes).
    { subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite ss_ss. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) bytes))) = olen + n).
      { subst olen bytes. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      subst M0. apply agree_out_wbytes; [| lia | rewrite Hlb; lia |].
      - eapply agree_out_weaken; [exact HAGa|]. unfold DeflKit6u.GDo. cbn [in_franges ds_strm set_strm cs_out_rev cset_avail_in].
        rewrite El. fold olen. intros x Hx. clear - Hx Hn; lia.
      - unfold DeflKit6u.GDo. rewrite El. do 7 apply sub_franges_later. apply sub_franges_here; rewrite ?Hlb; lia. }
    exact Hcl5.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, window + off, size): the copy into the window keeps DI *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_window : forall m1 m X off n,
  DI m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  DI m1 (wbytes m (zw (W + off)) bs) (set_window X (arr_upd (ds_window X) off bytes)).
Proof.
  intros m1 m X off n HDI Hoff Hn Hon Hni Hnl Hib bs bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
  split.
  { apply (DeflKit6u.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply in_Fd. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6u.RZ.
  pose proof Hnl as Hnl0. rewrite Ein in Hnl0.
  split.
  { rewrite arr_len_upd, Lw.
    pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst bytes.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Lw, Hlb, arr_slice_length.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + Z.max 0 n)),
      (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hib; lia).
    unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA6u in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6u.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6u.CST in *. rewrite arr_len_upd. exact HC.
Qed.

(* the model's read_buf into the window, for wrap 0 / 1 / 2 *)
Lemma read_buf_win_eq : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if rb_n X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (rb_n X size))))
          (rbx_cs (ds_strm X) (ds_wrap X) (rb_n X size)),
   rb_n X size).
Proof.
  intros X off size Hw. unfold read_buf, rb_n, rbx_cs, rb_io. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

Lemma sws_sw : forall X a w b, set_strm (set_window (set_strm X a) w) b = set_strm (set_window X w) b.
Proof. intros [] a w b. reflexivity. Qed.

Lemma call_rbw : forall regs m1 m X off size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (W + off) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= off < 2 * ws -> off + rb_n X size <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (fst (read_buf X (RB_window off) size)) /\ getr R 10 = zw (snd (read_buf X (RB_window off) size))
    /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X off size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hoff Hon Hni Hnl Hw Hcan Had Hti Hib.
  rewrite (read_buf_win_eq X off size Hw). cbn [fst snd].
  set (n := rb_n X size) in *.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 0%nat 2%nat A02. apartF 2%nat 6%nat A26. apartF 2%nat 8%nat A28.
  assert (Hbuf : 0 <= W + off < 2 ^ 63) by lia.
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (W + off) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (W + off) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [exact HDIa|]. split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & _ & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
    destruct (MEMCPY MA R1 (W + off) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M2; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    pose proof (DI_st_window m1 MA (set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))) off n HDIa
                  ltac:(lia) ltac:(lia) ltac:(lia) Hni Hnl Hib) as HDI0.
    cbv zeta in HDI0. fold bs in HDI0.
    set (M0 := wbytes MA (zw (W + off)) bs) in *.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (W + off) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (W + off)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (W + off))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (W + off) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs m1 M0 _ (W + off) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { subst bs. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite sws_sw. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

End Walk.
End FXG.
