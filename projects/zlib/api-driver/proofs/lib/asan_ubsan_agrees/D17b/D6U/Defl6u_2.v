                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): its slow runs over a text-local symex_open (E1/SymEx2Tac.symex word for word, its `run` written E1.SymEx2.run, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_2 () := KReplay.lz_vm "#%$EC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR6u!wH25Logic2eq00C8!w@[PropExec4getrK!xtD!z1>1Z!z&/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t5_8DSLayout6p_strmC!{Zx9ds!{U$us!xb9or!}F/!wP60!wn@1C!s|73not!uEy;cs_avail_in!t0y7!vO$rm!vM83and00!y%<2le!sB>t!ya=pow!uDy<!vN+ou!wYz:ds_pending!t/zcs_next_in!v`=add!}C`Z!}C&5zp!t6@opp!u\y=ds_last_flush!uB_7BitsLib2BR!#94d6Segs6u8s6u_segs!#;zoFd!w/=mul!w/y>ds_lit_bufsize!uGpRZ!#7l|wind!#3,z7ds_prev!t+}head!v:~_!x9`!#6A@ds_hash!t1$!#Ao9x00I!#AoZ6CatSim6msteps!#B`gmkst!~Yl7s6u_romC<!swc8!#E`$_23FXG4Walk7prob_pc!~Hzset!#6R-:!u7k15HREGS!#L6;4bool00!#7k^9!#E[$Tac6reg_inK!t;<list!#GW3!sF31K!t{A2!#9hf6BR_out!#G<g;dsl_scalars!swh:dsl_arrays!z,l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#E^&_bufK!#VcB2!v'f5cell!x`i8p!#=x%!u/<3na!~F?!sE$1!{Al6ZIface7arr_len!s~xget!#SHjprev!srkhea!#Jkh;z!#4ri!sw'9zsl_inpu!#=ue<DeflBlkApi6u:zsl_outA!#\`kKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!|@s3arr!#A^x8cs!yk&!#NL:6of_natC!#6R;length!tmy:cs_out_rev!#\\76eq_ind!x-o<region_fact!}pi6zp!#Yy_!ts69dsh!#FXj!s|,8!#=v$_iC4!x{&9micromega;ZifyClasses;rew_iff!w]7Peano2lt!siB5mkrelI!#:o?!#_S34Znat5Nat2Z6inj_lt!#gQ72eq01!sb>9is_nonneg!{[<>pow_po!sN'!#Oa7!#h`$!#aH<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xr$!#pw=!#J2$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#OMA1!sxA=!sx0C!xo<4find!#8\;3fs!#8y,5Lists7ListDef3nth!x;=prod!#S>]3D6S@!#=p,_free3ZRFK!t@A1!uA=snd!#su@;bv_unsigne!#9yj6uApi5dpu_S!sxo8dpu!#sp`!s{66dpu!#qB^!sy;za!#GWip_zalloc!tpuf!tph8zp_zfre!#hWe!#]5'9frame_img!#GPq6zrh_S8!#DV<modulo!tDr9zrh!zw$8!t#r7zrh_PB1!s}r5zrh_O!vC=eq_dec!#5\16Specif7sum!#at$!#@e8or!#`Y3!s@,2!zPh<zsl!#vo$!#[xh4cell!thm!#~='!#TPk!#ySB7add_0_r!t@h=!u:,!#J-g4DS6u<ds6u!#|tc!sz1?!sz$!#z1h!xx&<cell_read_at!#oNd3rdn!#`uC1!$;P:?!s<26BvBase=bytes_le_to_Z!y&<=mod_pos_bound!#A`59SatDivModCZ_mod!#I|%!s,&!#E;D7!#p~v;sx32_of_mo!#]x_!$59,6szwrap!#Q9oapart_ij!tq`FillWinMem5!sv$!#E+p:zr_!#U{$s!y:<8eqb_sp!#893!zc,7reflect!#O^=3eqb!#XE78!#XE$_rK!#H996Forall02I!}p_!xX%8sidecond!#u+`!st+c_deno!#9T_!#ux+3mkE!#I8<app!t5i6NoVa!#l\`!ss,2F!#xmi3F0'K!xOo1K!$JY?5Instr;branch_!sX$5K!#3Qh4e!#Sd$!sto2!v:p5!v:T1!#YZ?2!#Y<E8!sJF5!sJF3!#9jD2!#X#H3!#91i2ed!v<@!u$F3!u$I1!#6];9mod_small!#c3A9and_morph!sOB6eq_iff!#7Z8!#d_$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#e]Dapp!vg6!#b6:!y=E5Psatz06!sOK2!tLN1!{RF7!#f'75False!#Mp-!#;w81!#;%e9scs!#;&n=!tj%_of_rev!#Oh73and!u2a!t=,7pins_okI!#72n0!~-E4!#3ajvv!v#i8vb_go!#>5k8f!sup7rg!su$!#Che6!#FL$00K!srm!|Wg7flat_ok!sqf6sok_ok!#OwJ>Riscv!sE+8store!tXb!x%,>symex_!s{'!#4_2!#vA%e!#uWEe!#8-A7!#wP%!#]#<to_na!#4Wi8!zQ&!{Hj;!vE&ou!#}xf!#dP'4dfCu!{Pf9sym!$g5%!#F6p<!~1gsentry!~1i!sr&1I!vSp!#P\f3run!z'j!uZ$!ti%!$c[=N00!#rr@5bv_eq!#5Sfregs!#5Sj_reg!#9njchang!$CL`!st-sr_pi!$Fx`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#E$d!vF+_log!#eY[7CatExec6wbytes!#e9RZ_to_le_!sc%!#7|l@DI_s!$Ta-!$299x!$n698eq_tra!zHh6s!$Ev$!t679False_in!|Oj:!$U9$_sub!#M3E!#NTK4!#H~=3Pol!$w&A3!#X{S2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma szwrap_congr : forall k a b, 0 < k -> (exists q, a = b + q * 2 ^ k) -> szwrap k a = szwrap k b.
Proof.
  intros k a b Hk [q ->]. apply szwrap_of_mod; [exact Hk|]. apply Z.mod_add. lia.
Qed.

(* [comment removed for export] *)
Lemma rank_chk1 : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 -> 0 <= szwrap 64 (szwrap 32 (lf mod 2 ^ 64 + 1073741824)).
Proof.
  intros lf H.
  rewrite (szwrap_congr 32 (lf mod 2 ^ 64 + 1073741824) (lf + 1073741824)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 32); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap64_32_small by lia. lia.
Qed.

Lemma rank_chk2 : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1 - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9) mod 2 ^ 64
  = (szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1) - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9) mod 2 ^ 64.
Proof.
  intros lf H.
  rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  assert (E2 : szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1) = lf * 2).
  { rewrite (szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1) (lf * 2)) by
      (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
    apply szwrap32_small. lia. }
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) 9).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = 9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1 - c) (lf * 2 - c)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite E2. rewrite szwrap32_small by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.


(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* this text's run_gen over symex_open (its own pins / dVB / pv / F0 arguments); goals 1-5 = the five asserts, goal 6 =
   the run goal *)
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma zext32_small : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof.
  intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sx32_of_mod : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof. intros x Hx. rewrite szwrap_mod by lia. apply szwrap_small; lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition prob_pc (X : deflate_state) : word := if ds_pending X =? 0 then ((waddr! (AddrU.f_deflate + 0x14c)) : word) else ((waddr! AddrU.f_flush_pending) : word).

Lemma prob_blk : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  (flush = 0 \/ flush = 3 \/ flush = 4) -> (flush <> 4 -> ds_status X <> 666) -> (cs_avail_in (ds_strm X) = 0 -> flush = 4) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x84)) : word) m s6u_rom) (mkst R (prob_pc X) M s6u_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ HREGS R /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 12 = zw (ds_last_flush X)
    /\ (ds_pending X <> 0 -> getr R 1 = ((waddr! (AddrU.f_deflate + 0x110)) : word))
    /\ (forall r : reg, reg_in r [1; 9; 12; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_2 ()) [] "#BIFp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef2f1f0O<g009NS1F!tJ%9hS1Gf4g00:oS1HQ!uT$;RS1I!tY$S1Jg00<0S1Kg00<LS1LQ15Q1JO2dO3O2g00<oS1Mp,1SO1O3Q!s~$Q1Gf5Q!st$Q1I!v3/NQ1KQ!sj&N!sj&Q1Mg00>9S1O!u/$!sY$!vH$PO2S1QO1S1R!t%/6!t%1!w[$SO1S1T!t+-T!t+1VS1Up,1p!tU%V!su/7!su-1!su&WO1S1X!su-X!su,p,5flush!uf18!sl12!s+$!ul&YO1S1ZO1S1[!sy-[!tp0?bS1\f5O1O1O3g00ABS1]Q1Fg00A\S1^!tD'g00B:S1_O3S1`Q!sI$Q!sD,!tM'!tG&aO3S1b!sI6!z[$cO3S1dO2!x5$BXS1eQ1dO1S1fQ1e!s[%Q1\f8O1!w1'!uO+!s/%!w;$g!u%$!s$&S1hO3O1!zv%!si%g00C1S1ig00DSS1jf!{H$Q1_O3Q1d!sP%g00F1S1kg00FLS1lQ1_Q1\f9O1!tj$FhS1m!s7&g00GDS1nQ1N!uc'!s%+!ul&oO1S1pO1S1qO1S1rO2S1sO2O2Q1kQ!t'&iQ1jf:!sV%tO2Q1mQ1tQ!sM-mQ1_g00GaS1uQ1jf;!sR%v!sR&vQ!sy2g00IDS1wf<O1!sJ&!s2$Q!ty0!t_$xO1S1yO2S1z!si%!sf&JeS1{Q1jf=!vk$2Q1mg00LFS1|g00LcS1}!~B$O1Q!sN%>!sN'zO2!wy-!uR$?!w++O1!uD%Q!se+O2S1~!wj'kQ1lg00MnQ1s!v}$NKS20f@!u='!s2%!ue&f@Q!#4'GQ1DQ1EfCfBfAO<Q!xH$OoS21g00Q6S22!yh'!s%+1!#6I6!s;+ZO1S23!z$024O1S25!s:/O1S26!t$71Q!sO57!tQ:1Q24!sR1O1S28g00RH!ud=O6S29!v11g00SWS2:g00T4S2;!sV$O1Q1cO2S2<fCfBO;!v9%UYS2=!vuMDfCg00VhS2>fB!wz$XHS2?!s2&YfS2@fBO1Q1jfBO1O?!xS$!}B&[DS2A!sD$2A!t`&O3!sG/\dS2B!sG%B!sG-!yq$2;!s?%!uB'O3O2!#3F%^GS2CQ1>Q1>Q2CQ1B!s%$kg00^aS2DQ22g00_jS2Ep,2fxfHQ1HQ1<!wK1!~'/!s52!s8%oO1S2F!we3!wq1GQ1KO3S2HfFg00a1S2IO5Q!tF'1g00bBS2JfEO1f0Q2IO5!uw&!{?NGf0g00c^S2KfE!#8_'2!{Q'eCS2L!sh,!sE%!sf$f1O5S2M!w7'=Q1Gf1!#91&[!u0&NO2S2OQ1MQ1\fE!uN$3!sX9T!sX&PO2Q1VO3S2Q!sO9X!sO&R!#:a3S2S!sY9IQ2FO1!s^&TO2S2U!ta$iQ1j!td&!tf<!xC%YO1S2VO1S2W!sm&XO2S2YQ1MQ20!uP0!#4k'wfE!#4f,!t#'2!t#-3!tc+ZO2!y\4!#3N7!s%/p!yD1[!yW5\!t,&]O3S2^!#5~&6Q15O1S2_!#='$fTS2`g00g4S2a!x|$hAS2bQ2_Q2ZQ!s/%!#>P/7O1S2cO1S2d!t-&e!sM&2X!s/'T!s_4p!uc&!s?42Q!ss%f!v++gg00haS2hQ2_!}Q$!s$&S2iO3S2j!}]$iAS2kO3S2l!v{,3f1O2S2mQ1GfJf1O2O3!uk%i201rpB1120!~F%!s$/i211MpB0121O2i221R!s3$2O2f0Q21Q22Q26Q27Q28Q!#5q2Q2<fEfDO;Q1kQ!#5PNGfFQ2>!y9$2?!s,%@!yG%!zQ%!#5A+Q2A!sF%!#5<5Q2B!sB%!#576E!#576!tvSHfGQ2>fF!tv%!s,$@!s,$1jfF!tv4F!tv>F!tv;F!tv5Q!#7$6Q2D!wR$!#5V%LQ2HfJQ!#5j0Q2JfI!#5e]Kf0Q2KfI!#5`1Q!#5?-!#5#'I!~U,!#4\$!#4/-!#3j-I!#3j4!#3B'I!#3B8I!#3B+!}p+2_Q!{T+!{K%N!{K/!{F;!{A'!{</!xpNJfIQ2>fH!xp%!s,$@!s,$1jfH!xp4I!xp>I!xp;I!xp6!s{/J!s{>J!s{;J!s{3!ykGPQ2HfN!yk6M!yk^O!yk%M!ykHM!ykKM!yk>M!yk9M!ykHR!ykZ!wu+L!wu>M!wu;M!wu4!s]/N!s];N!s]1!xRGTQ2HfR!xR6Q!xR^S!xR%Q!xRHQ!xRKQ!xR>Q!xR9Q!xRHV!xRaBfP!wW;Q!wW1g00ia!#<1CSfRf=!#EJ&jlS2n!sY/fS!sR'fRO8!sK%l=S2oQ22!sB%fRO4!s>%mMS2pfRO1!s5%njS2q!sM'p!sM+109S2r!tY+fS!vf$g011FS2s!sz%g012PS2t!wn&sfSg013^S2up,1pO1Q2<O3Q1=!wD'A!sr&0O1g0151S2vQ1@O1S2wO3O1S2x!sP+fUf1O1Q!s?%!#@0&31x!wO$3!wK1!tK$!v,1T!v,+S!v,$Q!v$%!s=$fS!uY$Q2pfS!u{$Q!uv%T!sV&!sC%!uq-T!uV+!sf$Q!ug-TQ!ub4!u;/V!u;4!u65!}FGYQ2HfW!}F6V!}F^X!}F%V!}FHV!}FKV!}F>V!}F9V!}FH[!#=_Z!y01V!y0+U!y0/W!y0$V!y0+V!y0/W!sV$V!y05W!xw+W!y03W!y0AY!y0G!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!ztG]Q2Hf[!zt6Z!zt^\!zt%Z!ztHZ!ztKZ!zt>Z!zt9Z!ztH_!zt[!xf$Z!xf$Y!xf+Z!xf/[!xf$Z!xf5[!xU+[!xf3[!xfA]!xfE!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!z=GaQ2Hf_!z=6^!z=^`!z=%^!z=H^!z=K^!z=>^!z=9^!z=Hc!z=[pf]!xQ/_!xQ$^!xQ5_!x@+_!xQ3_!xQAa!xQC!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!ytGeQ2Hfc!yt6b!yt^d!yt%b!ytHb!ytKb!yt>b!yt9b!ytHg!yt[!xE$b!xE$a!xE5c!x4+c!xE3c!xEAe!xEA!t62d!s}+d!t63d!t6Af!t6>!ySGiQ2Hfg!yS6f!yS^h!yS%f!ySHf!ySKf!yS>f!yS9f!ySHk!yS[!x0-f!ww+g!x03g!x0Ai!x0?!sh%h!sy3h!syAj!sy<!y%GmQ2Hfk!y%6j!y%^l!y%%j!y%Hj!y%Kj!y%>j!y%9j!y%Ho!y%[sfj!ws3k!wsAm!ws=!sf%l!sfAn!sf:!xYGqQ2Hfo!xY6n!xY^p!xY%n!xYHn!xYKn!xY>n!xY9n!xYHs!xY]n!w`Aq!w`:fV!#fROqfpQ2>foO1Q2?!s,%@!s,$1jfo!#fR%g015SS2yQ22fqg016\S2z!ti&!#tl%g017jS2{g018IS2|!s8$8hS2}Q1^Q2>fp!$-v$1:@S2~!s:/O7!w_$!t'+;XS30!t''NQ2{!s%$|O1O1S31Q!sw&?!sc%Q!sr&?!sr9<dS32!sr,!se,@!se1@!se-g01>0S33!sj$Q!$5x&!v[&1SQ1j!sS$6!sQ%?AS34!sQ$!sH$!sD'!#\J%@PS35!sA23!sA%AjS36!wmMrfq!sg'<g01C=S37!sK$!vf&!uy&!uA&!sQ'5!y|/!}iGvQ2Hft!}i6s!}i^u!}i%s!}iHs!}iKs!}i>s!}i9s!}iHx!}i[!z5$sQ!|%3!z~'!z:'>fr!z:/!s5&!zy/tQ!{h/!{[/s!{[1s!s`6!{V:!s`0@!s`/!{Q%t!{Q9s!{Q&Q!{L%t!{1+s!{L&Q35!s<2!w=$!{BOuft!sb'<Q!{=-s!{=%!s,$!u$$!sL'!{=1!us+u!vU<t!vU1t!vU3u!vU<!s`0@!s`/!vU%u!vU9t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'!vU-!~jGzQ2Hfx!~j6w!~j^y!~j%w!~jHw!~jKw!~j>w!~j9w!~jH|!~j`w!zO<v!zO1v!zO3x!zO<w!zO1w!zO3x!zO9w!zO1x!z9+w!zO-!s<1!zOTyfx!sb'!zO0w!zO%!s,$!u$$!sL'5!}|7y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'5!}@O~Q2Hf|!}@6{!}@^}!}@%{!}@H{!}@K{!}@>{!}@9{!}@Gp+01A!}C`{!yn<z!yn1z!yn3|!yn9{!yn1|!yX+{!yn-!s<1!ynT}f|!sb'!yn0{!yn%!s,$@!v`%!sL%5!|_/!u5%}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$@!s,$!sL&5!{{Lp+01CQ2H!y/$!|%5p+01@!|+]p+01B!|/$!so$!|2G!t@&!|5H!sR,!|88!sq2!|;-!s@&!|>IE!|>Z!yM$!t8$!yP9~!yP0!wG$!y='!u0'!yV&!sB8!y\S!wR$!xU%!sk,!ye/!v3'2?!s0+@!vG+!sX+5!{~-!u-'B!tj/A!u-1!sB4!u-WC!sp$!sk-!u-3A!u-+A!u-+A!u-+A!u-'!{wJG!{w&E!{w9D!{waF!{w+D!{wKD!{wND!{wAD!{w<D!{wKI!{w[!yF'D!y&/C!yF1E!sB/D!yFZF!x+%!sk,!yF3D!yF+D!yF+D!yF+D!yF+!te+F!te/E!teZ!v\$F!sk-!te3E!te+E!te+E!te+E!te%!{'JK!{'&I!{'9H!{'aJ!{'+H!{'KH!{'NH!{'AH!{'<H!{'KM!{'[5!uk&!x},G!x}Z!wN$I!uh-!x}3H!x}+H!x}+H!x}+H!x}&!tGU!w~$J!sm&I!tG6I!tG+I!tG+I!tG+IO1O5!zDJO!zD&M!zD9L!zDaN!zD+L!zDKL!zDNL!zDAL!zD<L!zDKQ!zD[!x_QM!tc$!uL&K!x_$1kg01DMS38!sG$O1Q1k!sz&!s6+Q2rg01EbS39!t1@!vM-!st$N!si%!w'%s!s3$Q!$w$'DO2S3:Q1DO!#kR2p+01O!#}%@!ze1M!ze+M!ze+M!ze+M!zeNS!ze&Q!ze9P!zeaR!ze+P!zeKP!zeNP!zeAP!ze<P!zeKU!zeW!sT%f0Q!yy%O!yy2P!yy'Q!ytIO!yt'Q!sd%!yt-PQ!yg=R!$'jB!t`,Q!t`RP!t`'R!sd%!t`-Q!t`>S!$#2>!{G1Q!{G+Q!{G+Q!{G+Q!{GNW!{G&U!{G9T!{GaV!{G+T!{GKT!{GNT!{GAT!{G<T!{GKY!{G_!yX,S!yXRS!yX'U!t|%!yX-T!yX>V!$,dB!tNKT!tN'V!tS$!tN/U!tN>W!$%D<!z~1U!z~+U!z~+U!z~+U!z~N[!z~&Y!z~9X!z~aZ!z~+X!z~KX!z~NX!z~AX!z~<X!z~K]!#7G_!yFLV!yF'Xp+01W!yF/X!yF>Z!$/dA!xG%!sf=[!$/d:!z+1Y!z++Y!z++Y!z++Y!z+N_!z+&]!z+9\!z+a^!z++\!z+K\!z+N\!z+A\!z+<\!z+Ka!z+a!x^$[!x^>^!x^I\!x^+\!x^+\!x^+\O1O5f0!sZ2]!sZ+]!sZ+]!sZ+]!y:$!vU&^!$#P'!tb$!#iT$:Q1N!$ji,2S3;!w/,!sX+?!sX-!$k=7!#jR%!sM-B!sM2g01G2S3<g01HFS3=!tp&^O1O1Q!s5%!sW&1S3>!t'/1|g01IeS3?g01JES3@Q1^g01JeS3A!sm/O2O1S3BQ1u!s</S3CO2Q1|Q3?Q!sa$Q!s\%!t<'O2S3DO1S3E!s_&!tU,FO2S3G!tZ&lQ1_Q!sr%lQ3EQ3B!y4/!}?Jd!}?&b!}?9a!}?ac!}?+a!}?Ka!}?Na!}?Aa!}?<a!}?Kf!#PMY!{E5`!zD$!{3=a!{3Ia!{39Q3<Q!{%+!un$Q!zr3!z,3!v?+!zc$H!zc,!s<$S3IO2Q!z&2I!z&,H!z&0!uH8b!uHIb!uHFb!uHKb!uH,J!uH,!s<$S3K!uH5K!uH,JO!|JSh!|J&f!|J9e!|Jag!|J+e!|JKe!|JNe!|JAe!|J<e!|JKj!|Jg!y`$d!y`Ie!y`Fe!y`Ke!y`,L!y`,!s<$S3M!y`5M!y`,L!|$>!tw$f!twFf!twKf!tw,N!tw,!s<$S3O!tw5O!tw,N!{WRl!{W&j!{W9i!{Wak!{W+i!{WKi!{WNi!{WAi!{W<i!{WKn!{Wg!y7$h!y7Fi!y7Ki!y7,P!y7,!s<$S3Q!y75Q!y7,P!{-2!tN/j!tNKj!tN,R!tN,!s<$S3S!tN5S!tN,R!z]O20!z]&n!z]9m!z]ao!z]+m!z]Km!z]Nm!z]Am!z]<m!z]J22!z]]!xf/l!xfKm!xf,T!xf,!s<$S3U!xf5U!xf,T!z40!t/;n!t/,V!t/,!s<$S3W!t/5W!t/,V!ymN4!ym%22!ym821!ym`23!ym'21!ymJ21!ymM!sR&!ym;!sq/!ym121!ymK6!#5L_!xG720!xG'!xD+!s9'!xA2!sE+!u>%!xM+!sx4!sF&!s&$2!sf62!sfB2!sf,!yLJ8!yL&6!yL95!yLa7!yL+5!yLK5!yLN5!yLA5!yL<5!yLK:!yL[!w~14!w~B5!w~,g01LFS3XQ1!#NW/26!sg%^!$Au$!x%&!$X%9f0!$Wt'!wL$!t&$7i241z!tr$4frQ3;fEO6!st,7!$Xw<3;!su0!tX$O7Q!tr0?!t7+!tr09!$N11!th,!sW$8!sq%!tc&o!#Gb+fB!tj/8!$Nw3!sN'!st07!tg7@!t6+!tg0:!$EU1!tg,!sW$9!tg0l!#@r+f?!tg/9!$FC3B!tg2!tM,O7g01Lb!|NC!|4%p,2ra!|[/,2HH!|G%!~t&D!sD$!yj$!sN&zO2S3YO2S3Z!sN-_p,1SO2S3[!s5$|p,1S!%g};!s+&W!|f&!s$0S3\O!%l6$S3]O2S3^!t4'mQ1_!yT+!{L%1|!ye,3;!s^&O2S3_!ti/!xE+!s[+!xV+!s[0`!s[12!s[3!wJ'!#_|%!#Ef'2!sj-a!sj0!$l9&!t|,!$lJ,!s[,b!s[0!%wE'2S3c!s^&!s:'!vq0!%f}&S3dO1S3eO2S3f!vY&gO2S3h!s~/g01N;S3i!xt$!t+%j!uP'!s;'Q3GO2S3k!th+l!te-!%pB,3m!wU$|!s;,!{n&3>!v+0nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO!$2q$ZQ3u!#9CI@!#9C%>!#9C8=!#9C`?!#9C'=!#9CJ=O!#9CL!sR%!#9C;!sq-!#9C1=!#9CJB!$1[Z!wI$1kQ3^Q3t!wRJD!wR&B!wR9A!wRaC!wR+A!wRKA!wRNA!wRAA!wR<A!wRKF!wR[!wI$1kQ3_Q3s!wRJH!wR&F!wR9E!wRaG!wR+E!wRKE!wRNE!wRAE!wR<E!wRKJ!wR[!wI$1kQ3`Q3r!wRJL!wR&J!wR9I!wRaK!wR+I!wRKI!wRNI!wRAI!wR<I!wRK!%hFZ!wI%1kQ3aQ3q!wRJP!wR&N!wR9M!wRaO!wR+M!wRKM!wRNM!wRAM!wR<M!wRK!%f,Z!wI%1kQ3bQ3p!wRJT!wR&R!wR9Q!wRaS!wR+Q!wRKQ!wRNQ!wRAQ!wR<Q!wRK!%e,Z!wI%1kQ3hQ3o!wRJX!wR&V!wR9U!wRaW!wR+U!wRKU!wRNU!wRAU!wR<U!wRKZ!wR[!wI$1kQ3lQ3n!wRJ\!wR&Z!wR9Y!wRa[!wR+Y!wRKY!wRNY!wRAY!wR<Y!wRK^!wR[lQ3ng01OG!#Rod!#RD$!v\'S3vQ1l!s6'Q1I!&Fn$3wO2S3xO2p!#G;$=!wnP]!xy&>!w{$O!$2Z%!s0%@!s0'!w:%[!%|$&!#U|']!%3JD!t,$O1O2!#Y`/\!#Ww%!ss1!%$S9!si4?!si>!$vy8!si4@!si2!$nI&2]!$nI7!sT'!$nL/2]!sI$!sE-!$e|+!sB5!zK$!$W<P2^!t`&!sk+!$\u12!$8/'2!$8/'2!$8/'!sX$!%<HRp+02b!~x&`!~x9_!~xaa!~x+_!~xK_!~xN_!~xA_!~x<_!~xKd!~xZ!ze+_!|EI^!|E4^!{Z6`!|E?_!|E4_!si9!|E=_!|E4_!|E6`!|E<_!|E4`!|%/_!|E1!sB4!|EWa!t`&!sk+!|E3_!|E+_!|E+_!|E+_O!%=P:!t'$!w6?`!w64`!w66a!w6?`!w64`!w66a!w6<`!w64a!vr/`!w61!sB4!w6Wb!t`&!sk+!w63`!w6+`!w6+`!w6+`O!%>1Rp+02f!#4S%d!#4S8c!#4S`e!#4S'c!#4SJc!#4SMc!#4S@c!#4S;c!#4SJh!#4Sbc!{N?b!{N4b!{N6d!{N?c!{N4c!{N6d!{N<c!{N4d!{2/c!{N1!sB4!{NWe!t`&!sk+!{N3c!{N+c!{N+c!{N+cO!%?08!t%$!vI?d!vI4d!vI6e!vI<d!vI4e!v,/d!vI1!sB4!vIWf!t`&!sk+!vI3d!vI+d!vI+d!vI+dO!%?`Pp+02j!~o&h!~o9g!~oai!~o+g!~oKg!~oNg!~oAg!~o<g!~oKl!~ocg!za?f!za4f!za6h!za<g!za4h!zE/g!za1!sB4!zaWi!t`&!sk+!za3g!za+g!za+g!za+gO!%@S6!t#$!u\<h!u\4i!u@/h!u\1!sB4!u\Wj!t`&!sk+!u\3h!u\+h!u\+h!u\+hO!%@zQ2n!}=&l!}=9k!}=am!}=+k!}=Kk!}=Nk!}=Ak!}=<k!}=J30!#VUZ!yt'k!yt<j!yt4l!yX/k!yt1!sB4!ytWm!xX%!sk,!yt3k!yt+k!yt+k!yt+kO!%@}72m!tj/l!u-1!sB4!u-Wn!sp$!sk-!u-3l!u-+l!u-+l!u-+lO!%@}O32!{z%30!{z9o!{z`!$1Y$!{z$o!{zKo!{zNo!{zAo!{z<o!{zK4!{z[!yF'o!y&/n!yF030!sB/o!yFY31!x+%!sk,!yF3o!yF+o!yF+o!yF+oO!%@}231!te-30!teZ2!sp$!sk-!te230!te'!s0%@!s0'!sX,!%@}K36!{'&4!{'833!{'a5!{''33!{'J33!{'M!sR&!{';!sq/!{'133!{'K8!{'[5!uk&!x},2!x}Z!sp$4!uh-!x}33!x}+3!x}+3!x}+3O!%@}Y36!tL$!sm&4!tG64!tG+4!tG+4!tG+4!$yoL3:!zD&8!zD97!zDa9!zD+7!zDK7!zDN7!zDA7!zD<7!zDK<!zD[!x_Q8!tc$!uL&6!%@}%!%9}$38O!%9}/!s6&!%%yK!u|$!so$9!sd%!vy%s!s3$!${Y<3:!%@fM!tb$!zN%8!zN+8!zN+8!zNN>!zN&<!zN9;!zNa=!zN+;!zNK;!zNN;!zNA;!zN<;!zNK@!zNW!sT%!%@f&3:!yg2;!ygR:!yg'<!sd%!yg-;!yg>=!%@fK3<!t`R;!t`'=!sd%!t`-<!t`>>!%@fK!t`$!{G%<!{G+<!{G+<!{GNB!{G&@!{G9?!{GaA!{G+?!{GK?!{GN?!{GA?!{G<?!{GKD!{G_!yX,>!yXR>!yX'!xH$?!yX/?!yX>A!%@fi!vX$!tN$!s}$@!tN/@!tN>B!%@fI3!%jE'3!%jE'3!%jE'3@!z~NF!z~&D!z~9C!z~aE!z~+C!z~KC!z~NC!z~AC!z~<C!z~KH!#7G_!yFLA!yF'Cp+03B!yF/C!yF>E!%@fD3D!sf>F!%;-G3!%h{'3!%h{'3!%h{'3D!z+NJ!z+&H!z+9G!z+aI!z++G!z+KG!z+NG!z+AG!z+<G!z+KL!z+a!x^$F!x^>I!x^IG!x^+G!x^+G!x^+GO1O5g01P]S3y!wfC!$7'=!&II&!s%$31O1S3zO1S3{O1S3|O1S3}g01R2S3~g01R]S40Q3}!sV'}O1S41O1S42O!'Pa$I!'B3$43Q1JO2S44g01S5S45g01SZS46Q1^Q40Q3?Q1mg01T9S47Q3}Q43g01T[S48!sH$3O2S49Q42Q1JQ!s:%!sw%:O<g01U5S4;!$kN13!%l~$2S4<O1!$bL&?Q4!'RN$4;Q3DO1S4=!sA'EO2S4>g01UZS4?Q1NQ1yO2S4@!'QD&NO2S4A!$`6&y!uX&_!$aA$4B!x&%S4C!s/'D!sQ'!s_$Eg01VBS4Fg01V^S4G!t0%f1O3pB0000i252Ha!yW$5S4HQ4EQ4F!si'z!yi'!y2$5S4IQ!tr&rO2S4JQ!tg,r!tg,sO2S4K!t^'L!s/'M!t&&!tR&r!tR,!tL'N!tL1s!tL3Of1Q48g01WBg01Wh!u]'O2Q4AeS4PO1S4QQ4Lf4Q!s3%RQ4CQ2hg01XIS4SO1g01Y5S4TQ!s3'US4UQ1^!s3$Z3S4V!s3+QS4Wg01[5S4X!s;'[`S4Yg01\?S4ZQ4Zg01\_S4[g01]?S4\!%F\$]jS4]!yW,^g01^MS4_Q!s<%!yY%`O4g01_4S4aO7g01_TQ!t6&Q4[O2S4bg01`6f0f2Q48Q2`g01`hS4cO2S4dQ1F!s9%aHf0f!ux$cO3dg01b4!t2$_f1O3O4S4ei264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q44f0i297__arith!s<$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&4!s7$<!s='=!s=&6!s7$=!se'>5cstr0!s5$>i2?4cstr!s4$?O4O>Q2s!#3Q$g01bSS4f!uL$^g01c0S4gg01cLS4h!s<%O2S4iQ3}g01c!$o>$1Sp,2sp!#420O6S4jg01e>S4k!s`%!yY$_O4S4lO4S4mO3g01e^S4n!sF&4mO3!#6?$1!$DU$!#mi%g01f;S4oQ1<f0O2S4p!{g%4pQ3fO2O2S4qf4f1!'gv%2S4rO2i2@2Hx!{U$@!s+$!t#$4q!#7@/L!#7@0!sQ$!#7@$!#6a_41Q3~Q40Q41Q!#6#-oO1S4s!zS&tQ45Q!#5u0Q47!sY$s!#5W%4sO2!#5h&:O<Q!#5X4J!#5X&u!#5X/u!#5X$=Q4>Q4@Q4DQ4HQ4IQ4JQ4MQ4NQ4OQ!}t$Q!}m'!}[$Q!}c&Q!}^&Q!}Y&Q4W!|?,YQ!}E$Q4[Q!};$!|x&!tz%_Q4`O4Q4aO7Q4bQ4e!{p%!{d%!{['tf!zI%9!z^%!z{%!{//!z|/!zs%!zk6Q!zf'Q4gQ4i!vW$jQ!yr%vO3Q!ym,v!ym1!$q\+!y_/k!y_%wf6f1Q4r!#>#%!yQ/w!yQ0N!yQ:g01fe!yG3HPO4!#7Y$p,1SO2g01h7!sK=!$ti,g01iL!sP83mg01j_!sl9!'gU'1l2S4!&Jx$!y&$1mQ!s5+!'g/&PO2S4yO2!t<$mA!sxCnTS4z!sx1!s5'Q!sm+o!$|$Sp,2HFO:Q1]!$wR&!'q3,!${D19!#DB%!s$$S4{O2S4|Q4{O!'fD4!s%5;!sc/!sk,}!uD%l!shF!s%$3d!sn7!s$%Q4|!u~%217Q1D!u{/!#6$3p,2HLO8!#F9$g022MS4~p,1S!#3-$50Q1_O3g022m!sqPQ4~!${5,!sq$1!sq'4F!sqL!$~l$!$|n'g025]!scJS5!#@6&!${t-53g0272S54!#IZ+V!wI$55Q1_!t1$7RS56!u=&!s<%3S57Q1eQ5!%-3$!sD+!si+WO!%8j&S58!sP$8O1!'t<'!sN,X!t9%9!sQ&:Q1~O2f0Q5:g0282!sU3Y!s}-;Q1~f0O3i2A2UZ!~x$Af0O1!t<$:O1g028LQ!sM$!#Im$0O!#BV$!sN&i2B1si2C1ei2D1nn200112B00021012C1012DpB212BQ1]Q57!tj$g028f!#yI$3X!$&E:3WO1p+02HO7g02:8S5<!sY,!%%,32!w6&=O2S5>Q42!%$K1!%4_2!v{%!%:G%5g02;@!t+&Y!t_<X!t_%IO7Q!tZ+Y!tZ1!zR$?Q3{Q59!s}$<R!sO&Z!s}<Y!s}%J!s}/Z!s}1_O2S5@!uL&!'tO1!xA+O2O5!%3@%5!ub$!st+\f0!sb=[!sb'!xD$4f0!#@3,2=c!#7_+1S5AO6!s|,[!to,!t'<Z!t''g02>D!t]'!v%<[!v%%L!v%/\!x\4:O1S5BO2S5CQ3{!%:B'!u@&5g02?Wp+03]!#7J'+03\p+036O5!t#,]!%3R1gO1S5DO1S5EO2S5F!uL$w!sb$!s}&@kp+03^!s}/]p+037!s}/^!%4Q41!'gm$5!#UN%S5HO2S5IQ3{!#UH%]!t/&BBS5J!sn&_Q!sH/^O1Q4~!s3-!#;/$2:Q1J!{D${O1S5KO2S5LO2S5MO2S5Nf0!#BU%5NO2O8Q2CQ4T!'O`$5OQ5O!#V~&?Q5OO1S5Pg02CRS5Q!tR&`Q1MQ5IO1S5RQ3{O4g02DXS5SQ5Of0O2S5TO3!#85'E:S5Uf0!tx/_!tx+!ww%VO2S5WO3O2i2E2bs!z2$E!~p$F7!sZ-5V!#DH5!$[Y$2S5X!#DH-5X!#DH+g02F^S5Y!}H3ZQ!%5E%_!s7&!%9A$_Q51!#P4,000S5\Q5Y!#:I,]Q3[Q!sU,0!sU3^!#Ec0?!ua,_!#R=+5B!#R='!ux%`!se'a!s/'b!#R=/5B!#R=35c!#R=/!sn%d!#R@/5e!#Sf&PO2S5f!#Sf,P!tO+4yO2S5g!tF'h!s/'i!#Sf0P!tO5j!tO04y!#Sf15k!#HZ85hf7Q4PO1Q5af:!s0%!#Hnh!#5m$lQ4_g02GOS5m!sB-NO2S5nQ10Q1:O1O3S5o!#I<%S5p!#I?;5`!#I?&i2F!#Q0$21!s7$Fi2G!#QA%!#I[$G!#IaFi2H!s[&8!s7$H!sa%i2I!t'&!t<%I!t1'J!s=&2!s7$Ji2K!s7&3!s7$K!s+$!#JY&3!#Pc&_Q5W!xO%5W!y0$!|_$H2!|_&`O1p+0!%bn$!}a&IRS5qQ5B!}`,`!}+$O2O!s\-O3Q52Q53g02J`!#`/b|O1Q3}!#PT%!s7,!#PY+3O1!#XA$5r!#PV8!s['!sS+!#_9$!s4%O2S5s!#_k$Q49!#Ph7!%nr%S5tO1S5u!#3I,t!s>%v!#Pn%5ZQ5\Q5]Q!~=25_Q5bQ5cQ5eQ5fQ5iQ5jQ!{^25Y!v^&n!vo&S5w!t8&!s>+O2Q5d!|V'!wG&40!sV+xO2S5y!#3n0zf2!#]'$5{Q4Lf5!s3&|Q5hf8!s3&}Q5af;!s3&~!|sk!v}+60Q4_Q4^!#RkB5r!#Rk/J!{H-!{e%!|&%!#Rw:!|1&!s\-F!sn-Ki2L!{y&!#[o$L!s+$!#ST'!yv&!#f]$42O1S6!#O8&3Q2dO2S62!yt9!yQ'Q61Q2d!ys&2dO2O<Q5uQ!y3iwQ5zQ!x1$Q!x&$Q!w{$Q!wtg^Q!#aY'!u+$!wlB62!wl~!#4V$!wa2O@g02L5!#X&%!~'&g02MB!#_Z?63Q4lO4!s]&3}Q!s7&O2g02N[!#C%%!$eF%2g02O=S64!#pE/!$ec&g02O`S65!sZ2O2Q!s:+d!s:&Q2`Q!sl2!%w6&S66!#tSI!%q}%3!%q}4`Q1=f3!+6\62!#Dc,!+/]467!+,^$68!sb=!%Ri-!s/+q!sq3!s{/9!s{&:n010!s#$20!#rh%!#v@Z!%sj'3!%sjJ3!%sjM!sR%S6;!#vC<!%sm;3!%smJ3!%smX1!t;0!'NQ&S6<g02P=S6=!#@I$!}^$!y\Hm!y\&!'Kj368!wh&S6>!wkXl!wk+j!wkKj!wkN!%t$$6?!wk=!'K{5f2!vN&@!wfD!'K|W!#RD$!#S-%!wj%gO1Q!#S5-iQ5FQ42f0!#Rr':Q1_f0!#R[-h!sJ%Q1_!#S{'!ss%h!ss%!#Bx&f0O2S6AQ1mf0!#vs$6BO2S6C!t$%p!#SN$_f!$[X%!#H}%_O2S6DQ4BO2Q54Q6;!#4B$!#[i'!s7%3S6EQ1eQ6EO1S6F!sG0?!sG&G!sG$GO1!z'I4!%x%%3!%x%%!yoZ!%wi'3!%wiJ3!%wiM!sR%S6H!yo=!%wl7_!v2&IO1S6J!ys+S6K!yv84!%wn]!#_V-k!t|%L!tL&Mp+03c!#_K$dQ!~mT43!wh%41!wh,S6N!wkU42!wk'40!wk/S6O!wn>4!%r~$3S6P!wq>f2!sJ%Q!wd8!sj'Q1kQ!wB;5!wB9S6R!~=N6H!~60oQ5?Q3{!~6-D!}1'!sJ+n!sJ%!~60!x7'!%{7$6S!s;$!#e\%f!#iB$S6TQ1~!tM'S6UfGQ1_f2O6Q1]Q6I!sC$S6V!sy3o!sy%W!s;$eQ6TO1Q!+UL&!sr'Xp+03_Q1_f3O6Q6J!sG+S6Y!sv2!vx%S6Z!#41%!#4#'sO2S6[O2S6\!s}']p+03eQ1_f4!#4&$6DQ4KO2S6^!s|3!#>e%!zc$6T!+[W'!sp'`p+03hQ1_f5O6!uc$!sG&S6ag02P[S6bg02Q<S6cg02RJS6d!w5%43g02SVS6e!xb$g02T`S6f!{s$bQ1^p,1S!s0%Q1Q!s9'!zi%!s='!#[/&!s5&!zb$2!s6,!#g'?4!%yd%S6gO1S6hO2S6i!s`'_!s/4u!s\/S6j!sG3!#O1'2!#O1&6kQ2hQ1^!{t%lO3O3S6m!+Il+!s$%g02U=S6n!s0$VJS6og02WSS6pO4S6qO3S6rg02X]S6sQ2kg02Ykg02Z]S6tQ3wO1S6ug02[kS6v!$4z/!s%b6!u]$!t-$xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO4S7BQ2bQ!yQ$]9S7CQ!u\%!sG%DO1S7EQ5=Q42Q!uu+!s=%FO1S7GO1S7HO4S7I!sm%Q!vc'^GS7JQ7HQ6tQ1_O1O4S7K!sJ&7CQ7EQ1JQ3{!sE/L!si,4cQ7J!sB'!sJ/M!sJ37A!sE$cO1S7NO4S7O!t305B!t3$!x$-!u&%PO1S7QO1S7RO1S7SO4S7T!u9/!t&$S!tI/U!t#,6vQ!vj%VQ5E!v:$!sM,W!tN-VQ5H!tN0!t<%XO1S7YO1S7ZO4S7[!sX'MQ2hQ6c!{6$7\O3S7]O3S7^O3S7_O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eQ4;Q!|v$7f!#@u%!}#$7g!#Ykm4>!}0'7h!#Yk-4>!#Yk9@!sV+i!#fX17j!#TV:p-0Q1^!#T\2g02_9S7kQ1^f1O2S7l!#Tf&g02_WS7m!#Tk6g02`;S7n!sB;_S7o!sB7f3O6S7p!#Ui?g02aCS7qQ1^Q13O2S7rg02afS7s!#U~%3w!#U~'S7tO7S7uQ2vQ4ZO1Q7tO8!#V;:i2M4__x1pB012Mi2N4__p!s4%NS7v!v?&1kf1Q1lf0!t6%2S7wQ1lf1!s5$!#=o,M!s+$NS7xf0Q3v!#b$'+01ZO3S7y!tC$!#WM~!#WM,Q1lg02bMS7zQ6qQ7AO2S7{Q!s4%6uO2O2eQ!#:]+!sJ$BO4eQ6!}O%rQ7IQ7dQ!#q}&43Q!#z,$6iQ6ifJ!#Cw%6i!v@$F!#:BE!$oY$2S7|O1S7}O2S7~f0!#|s%4Q7fQ!|Qh7hQ!{Y=!tu$!{Y7cWS8!x[$!{_%!#R^$!#]N%O4S8!#]SHg02d5S82!so$rQ!zq&!+z/%2S83O3S84g02dXS85Q84!#]sA!zV'O4__x!#Br$OS86!u<&!w<'f0!}_$87Q87O3!zI-OS88f0!wQ6!'>0$2O1S89!$+/-!tD$!z_~!z_04~!yT$!#xM04!tc$:O2S8;O2S8<O2g02e?S8=Q6iQ8<Q3~Q!#Pn'6iO2S8>Q1m!sC%O2S8?O2Q1kQ!s<+!t//1JO2S8@O2S8AO2S8B!t+%bS8CQ8>Q8?!s+$Bg02fKS8D!s4$>Q48p-0Q8>O2O3Q45!wD'mQ1^f!#Dj$3!s4%!xp%g1S8EQ1m!$@?$O1i2P1y!sM$P!sS%S8F!|T%!#er%6iO2Q8<Q8Ag02gOS8G!t1'!s%/n!t=0!s19!$;]'8!tY%h5S8H!tg+hXS8IQ1n!tg&4O2i2Q1m!sc$Q!s+$DS8JQ1NQ1N!#nR&NO2S8KQ8;Q8@Q!tg82:!tgE!sJ$!tg+Q!tb'Q8IQ2:!t],!tX1L!wx%Q4:Q8:Q1Jg02i<S8M!#ii%!s%%3?Q3?!tD:46!t>&3?f0O!#Mr&3S8N!$BW,OBOBS8OO<O6!#41k!#z[$!y~%P!#z[+8@!#z['!z=%Q!#=9%8R!s/'S!#z[/8@!#z[38T!#z[/8A!#9x/5S8U!#?&+!#>R'8V!#?&/@!#?&9B!sV+WO2S8X!#?,/8YQ5{Q8RQ5|Q4LQ5}Q5hQ5~Q5af>!#q`$8Z!#?:$!s%+!yC6!#L~$4Sg02iaS8[g02jMS8!#6:%k6S8!#=f$|O2S8^Q!s?$Q!s:&1O2S8_!s:02!'z^%2S8`!s9'!sa$aO3S8b!#KZ%k_S8cO2S8d!tK%Q8[!sl04!sg$e!t<1}O2S8fQ!sp%gO3Q8cO2!#9/&O3O3S8h!#oG'!#91$!s+/!#91%f3Q!#9M-6O2S8if7!#9P-jO4S8kf2!se0!sU%5O2S8l!sU1m!s51nO4f!tN7!sg%4O2S8of7!s5&7O2S8pO4!si1q!s5/O4S8r!#;2'!#Cr8!#qv@5lQ7sQ83!#Bn&8s!#Bi+!suY4_Q7r!su+t!suC!#E[8Q!#EV99O6S8u!tRA!#=g'!s/&!#=m$1!,;E$2!s6&2fO2S8vO3S8wO3Q7sQ!$'M$!$'B%xO1O3S8x!u>&O7S8y!u@Z!wEF!tq+2VO1!#GB+8z!u};:O6S8{O7S8|!td~!td%gO2S8}!tb+~!tb;;O6S90O7S91!yY`!w|%83!tN'7O2S92O3S93Q85Q8w!tY'94!urz4_Q9!#zg'!ud:<O6S95O7S96!tT,!w1\!#E1'S97!v<B4Q4_!zj-<O3S98!ze,99O8S9:O8!s$,!#F,@!s+$Oi2R4__x!#IT$Ri2S4__x4!s4$Si2T4__x!#cC$Ti2U4__x6!s4$Ui2V4__x!&Nn$V!s+$Ni2W4__p!#=V$Wi2X4__p!t$%Xi2Y4__p!t$%Y!#9uD!#o3$1O2S9;!#<{$!s3%<Q1kf9!sE$|f2Q1|f5f6O2S9=O!&H:&!#EN'f9O2S9>f;!s:%9>f=!$3Y&Q1|f6f!yx$?Q1|f8!sR%!$zN%!t>%8O2f@!su-Q1|f7f8O2S9A!#>`$9A!$St%!#<q-!s+D!#Im'!s+$R!s+$S!s+$T!s+$U!s+$V!#Q\$!s+$W!s+$X!s+$YS9Bf0!tq$!#aV&GO1O1S9C!#eM$9DQ3]Q3gQ3j!$F6,1SQ3FQ3EQ9C!#K/5G!#K/'9E!#K/+fDfUp+01_p+01cp+027p+02Gp+04;OB!yc$9!#JP,!#KRwi2Z!$0N%!$eP$Zi2[!s7&!{;%[!s+$!$'|+3O6!$Dh$!$D`-5PQ!$DS&44Q1MQ1|Q7zQ!#g-$6Q!#g%d3!s6+7~Q!#fPC!,E&$9FQ!#fP:3!#Cj&9G!#fP,9HO3O3S9I!#fP2Q6nO3Q6oQ6pO4S9JQ7EO2S9KQ5=O2O1Q42O4Q!$Fz+Q!$Fu%7zQ9JQ7HO2O3!#HE%E!#Vn5I!#Vn0KQ7c!#U]~!#U]+!#3#5!#DH73{O2S9L!s:1zO2!#DE$9M!#DE3S9N!#DCE4!#C'/3O2S9Of4!#Bc/9Pf2!#C',9Qf!swBoO4!si/S9R!sx3S!#C]B!#C0D!#B[[!#?_<6O6S9TO7S9U!t&[!#?#;7O6S9VO7S9W!t&'g02lKS9X!#<FT84Q85Q5l!#;`&6S9Y!#;WN!#;O$!#;G$!#:u$!#:m$!zJ69;Q9<!#9d+5O2S9Z!#:+$[Q1kQ9Z!#8|$\!#9j+4!sL%]Q!$8,%loS9^!#9$]!#8n%S9_f0!#8E%!#8B/!#[~-fAfRp+01`p+024O:S9`!uu$!#cp~!#cp/!$%O&!#cq%HO2!#cn&!#mB%2S9aO3O1!#403K!#400LQ7b!#cx/!#|1%Q1_f4!$$q/!$&h&!#cG+S9b!#cJ~!#cJ,!$AU_5l!{,0S9c!$AP<I!$APBS9d!s/$!x:lS9eQ4~Q1_Q5MO2S9fQ8=!s4%!#a-%6D!$V>&!sF$gO2S9h!s?0!#`~/cO2S9iO2S9jO2S9kO2S9lQ8CQ6DQ9g!s+$kQ8DQ6!s%$!#`w$6DO2O3S9m!#`z=8F!y+%!#^e&_O2S9nQ5MQ9jQ!#`N^!#_f'8KQ5LQ9i!#_[_!#_&-5KQ1cQ!#^}M8N!{c$c!uZ'!vj$oO<S9pOBOBS9qO<O6S9r!{]T!#^^$!w^%s!#^^+9iO2Q9k!#\_%9t!s/'u!#^S/9i!#^S39v!#^S/9j!#^S19w!|x<8VQ!#]p$!|x/9t!#]p$Q8Z!|~G!#Nd\!}=-xQ5p!$Kl=!{H%5`O!$Kt0!#GF;S9!#st$!}PeZ!s+$!#G3[9KQ1JO2O1Q3{!#DZ=!#7P'O3S9z!#Db=L!#7X0MQ7aQ9n!sy&9aQ9aO3!s[4MO4eS9{!s^-OQ7`f5!#9-&!#un&7NO2!se6O!tB1TQ7_!#8t/CQ3{Q6jQ6jfF!#un&j!|B$!td%F!#u=~!#u=:!zt3!#}^+!zXA7rQ85!#_W+!#@i@S9|!u^+f0!u]%1!s>$}f0!#K]+D!#K]$~O!$ay$!#sh~!#sh2jQ5MO2Q8=!s1%!#sE0jO2S:0Q1m!sN'S:1!#TG$!s<+9!sJ$2O2Q8CQ:0Q:1!s+$2Q8D!s/$0!#9+%:0!#r}A8F!y9%!#rS&jO2!#8~%!#6G$!y0T9sQ9uQ9vQ!#55a!yBA!#HZQt!ysD!#\[/0!$T?$!#gS':3O7!#^<e!#gU+:4!t_H!$j1':5O7S:6!#IIBS:7!xS$!#Zq&0O2S:8Q6[!#[X%;Q1mf!$gn&S:9!#H@-S::f0Q9C!#X<$!#|b-!#X<}!s+$!#7qd5B!#7qD7S!#UMAT!#6M0UQ7^!#UM~!#UM/!{Ts7p!zo-!#PeV!#6m$!#>G+:;O6!#P_GNS:<!$3g'Q:8f1!#bb&f!$Y`$Q!#Og3!$3i+:=!#`y$9~!#`j$:>Q9~p+048O!$po$!#Nz~!#Nz>SO2Q!#Nj9U!yM1WQ7]!#<t/!$W,%Q1_f:!#Nj+9bQ!#Jr'8<O2S:?!#Jr%!$+z'!#JY'!sF%@O2S:A!s?&8QO2S:B!#JQ%:@!s:%Q!#J;H9n!$']$Q!$#F$S:C!{Nl8PQ8SQ8TQ8U!#83+!#}46!#FB`9x!#oBG!#mE+!#F?Bg!#F?K:!%5E$!#5L~!#5LG!#5'%VO2S:EQ5E!#c~1!#F'?W!zq1[Q7\fC!tCG:EQ5H!#6iEZ!#6iA[!#GT2!$F4%Q9{g02mLS:F!sB%O2O6!s$7g02mmS:G!s|/!$G%%BQ7eO3O4S:HeQ:Hg02o:S:I!sv$!tT'4Q9J!,rm$!$G[%!s/%!$Gm'!$HP'!$I$'!$IP&!$J;+!s\+!$K;&!$Kc+I!tZ,!$H]'O3O3S:J!#i:+S:K!s/'Lf0O4Q!uD+4Q9JQ:LO4S:MeQ:Mg030NS:N!w1$=!$Yw%!-6/'J!$m3$:OO2S:PQ!-8U-k!sX9N!sX&QO2S:RQ1RO3S:S!sU52PO2S:T!,{Z$:U!sG6RO2S:V!,{R2:W!sQ6NO2S:X!$]>+!'K7$3S:YQ4FO2S:ZO2S:[O2S:\O!u}$2Q:NQ:SQ:!sV$1!s4$UQ:[p+040!s4$WQ:Z!$\#$:NQ!so$!$[i$1KO4!s$'!tY,!v;$!#ol+7!#ole4!$WoJ!'Mu%S:]O1S:^O2S:!#p<4!#pE3!s\$S:`Q!#pE:4!#pE&:a!#pE,:b!ym%c!#pE@:dQ7VO2!yA1:R!vC&:dQ6vQ7?O1S:e!sL4T!sL,7E!sD4V!sD-A!sD4X!t01FO1S:f!sL&4F!$aq+S:geQ:geg030iS:hQ:d!yb&bQ4hQ1^g0327S:iO2S:jQ!%ZR$:iQ1JQ7VO4Q2bQ!s=0NQ:e!s=6TQ7E!s=6XQ7A!s=6[Q:fO4Q2hQ:jO!,~^-:kO3S:leQ:lQ:NQ1kQ3[Q1m!%>h1!s%~!s%N4}!zM$!s$<S:mO1S:n!sLA!s$CS:oO1S:pO2S:qO2S:r!xs$!$#D'QO2S:sQ1mQ1QQ!sM%tO2S:u!sM&3vQ!'gH+!%3@$:vO2S:w!sG'c!sc$!}O'!si%xO2S:y!t81!}b$5!}7%z!sZ$!s8'Q1IQ!uc%{O2S:|O2S:}!sc1!~7A!'Xf%S:~O1S;0O2S;1O2S;2Q1mQ;!%L+&:!$gn$;3O2S;4O2S;5!t31u!su/S;6O2S;7!si$6Q!ti$;8O2S;9!s\0!~e+5!~e';:O2S;;!s_$:!uR$nO1S;<O2S;=O2S;>!#6k$;?O2S;@O2S;AO2S;BO2S;CO2S;DO2Q:NQ3[Q:qQ4;Q!uN%E!t@&!uW%F!$[XnA!u2+G!$CT/A!$CT9C!sV+H!$[X1;I!#Mw~!#Mw-:4Q7pO7S;J!#Mz':4!#M4I;K!#M4+6Af!yC$LQ9;!#L|5;Mf0Q!%LT%+027O3S;N!sy$!#Lu~!#Lu-;EQ!x\h;GQ!wd~!wd2!$_]A!$A,+!$_K%\O2O3S;OQ7sQ!$@W'S;PO7S;Q!xO+!#ZME!sv%:pO2S;R!sn+S!y/KT!$_~0Q1|f0Q!']i+;UO2S;V!#Z`$!t3%W!yK7Xf0Q3[!yK0Y!t=$!%8W~!%8W/Q:NQ:uQ;D!s/$sQ:t!y_~!y_~!xa@!%mY%{O2!#`h/!#Yp0!#aJDg033E!zN01P!zN%Z!#Qs&!yUJ[!#3^+1lQ4{f0O2f!%gF&_Q1Of1!%PG$;\!$f]7;]f0Q3Y!%=;$+02;!#Yi~!#Yi5!#3r~!#3r~!#3r?7r!#3\/!y1K;ZQ4_Q!#3K'!xqK^p!$lH2!$Ch&mQ;\Q:p!xg9_!'rm$4{!xj$O2S;`!xt~!xt@!#3C%wQ;CQ:NQ3vQ:v!y0~!y0-Q;KQ!#<_$x!$oH-]!{l~!{l~!{l{u!#;VO^!z~Ra!tg&7w!#;+$43!zo9b!$t73]!ze~!ze=yQ;B!ze$cQ:x!ze~!ze8!$:X,+01cO3S;c!tl$!#DK~!#DK~!#DK~!#DK[eO2!$^4$!$]y-;d!{m+!#CeLe!#Ce7e!$T5'S;fQ!#CX8gf0Q3c!x]5!&6;%!wm-!{Y~!{Y&}Q;A!s/$zQ:|!{Y~!{Y7!#Tg'GO!-j%$!s5,p+04=!#@?~!#@?~!#@?~!#@?5!$$[/!#LEL{!$eF'!{XKi!{X/!$#j$mf1!sp$!{M7j!+3\+!xE'!xQ~!xQG!{Z%;5Q;@!s/$2Q;4!xe~!xe1!v['!s%'!$T1,!$RR~!$RR+!$QpD!$Q6+Q97!$PC~Q9[Q9\!$A>&]O2S;k!$#'1!$#76!$Of<;l!$Of8!$`]/A!$`]$!$`X$O!yZ%!#3c~!#3c~!#3c:!$ztFQ8dQ!$[Q+;m!$[Q+!$vQC!$rkD!$qOD!$p5D!$oGD!$n;,!#>=@4!#5H+;3!$sh+;nO8S;o!{J`T!s+$U!s+$V!{\0B012X!s+$!$lXFkf7!#>~'1|f3f4O2S;p!$l>57O2S;qf9!s:%;q!$lH$!$CC$]Q9?!$l+-6O2f>!$km%=!ur$!|o>!|uC!$k_H;rf0Q!$kED!}J/!$j}<@!wH$!#8g~!#8g49Q;?!s/$7Q;8p+021!#AH~!#AH-iQ!#;u$mQ1_Q9CO2!$<g'!#;g~!#;g:>Q4F!s/$;Q;=!#DC~!#DC8!#m2'G!#m2's!s-$Q;sfW!#DD~!#DD~!#DD~!#DD65!#DDV;<!#DDSt!#Lv/mf0!&,m&1mf1!sw$!#DK6u!#DK';sO2S;v!xJ~!xJ;O4!$,0/!$,6,!#6o%g033hS;w!$,8%8!$,8e5!s6+;1Q!$+_:;6!s84:!$+>,;xO3O3S;y!$+>@;zQ7>O2S;{!#ah%{Q:p!#9G'!#yk&;wQ;zQ7?O2S;|!sO&|!sO>@O2S;!&1|%;}Q43!sO;DO2S;~!sO&~!sx>FO2S<0!sO%<0!#K_$!sO8GO2S<!&+L%<1!#=f$!sO8RO2S<!#dV%<2!sx>YO2S<3!sO&3!{d%2!$-3/!s$%S<4eQ<4eg0352S<5Q;zQ!$-4$46Q1^O2S<6Q4k!$c:%7>Q:pO4S<7Q2bQ!s@0?!s@&8!s@4@Q43O4S<9!s@4D!sZ&:!s@4FQ:{O4S<;!s@4GQ;!st$<!s@4R!sZ&=!s@4YQ;<O4S<>Q2hQ<6O1S<?O3S<@O3S<A!y~/S<BO2S<CeQ<CQ1KQ4FeQ4FeS<Dg036AS<E!|@&9!|@f6!$6RJ6!$'A%<FO1S<!yC$HQ!|q;!$'$'!s\$S<I!sG3!#9{'6!#9{%!}7-<J!u|%K!}7@Q<?O2S<LeQ<LQ:Ng037PS<M!$=k%8!vA&:!vAf7!vAK7!vA'NO1S<OO2S<P!vAE!s\$S<Q!vA<7!vA6R!vA%S!vA@S<TQ4kg038^S<UQ2`g039jS<V!%fL%!&UB%!+|b$<WO3S<XQ2kO4S<YO4S<ZQ1kQ!vq-!su$Q!sp$Q<VQ!%d{$!sk%5!$`k$<[O3S<\!sk&]O4S<^!skEHQ!s^%_Q4cO4S<`O4S<a!$0J$<b!$01$!#3_$5!xb$!+Yb3<WO2!&HY$<dQ4;Q!wG%e!s[&!wP%f!$0Un!$/}'<g!t3&!s>+!$0U7E!sV+hO2S<i!#J9-S<!$WQt!$09,!$^gE!#fD+`!$_k'!#@-I<k!tr&;L!uj&1|f!&P6$!#@$7<l!#kS4e!#EJ~!#EJ5<eQ!x|h<gQ!x%wd!#T&I!#kA0<W!#kA&!$T6+!x1Jm!x1'!%nH$|f!|_-!x17n!#k#4e!#E1~!#E18!$>p,7zQ<T!%9K$<o!z:&!#3%%<o!uB,O2eg03;6S<pQ<TQ<XO2eQ2`p-0Q4n!#4@&YO3S<qg03<AS<r!#4d/f!sJ0sO4Q!so&sO2!&>%,101eQ<ZeQ:NQ<^Q<b!#4m,FO2S<t!tj%p,1SQ<[!#4h'u!zW~!zWh!#3ZY!z]$5EO2!#3bSv!#3b7!sq$!zW8w!$=W/9O3S<x!s~$!#3`~!#3`~!#3`qQ!#3`X[O2S<y!#3c1S<z!x5K{!x5'V!#3f+!{],|!x87}!$<D/!x8$~!t%$!#3g~!#3gCVO2S=0!z?&!#3g%=0!uC-=1O2e!~t'\!#3e6]O3S=2Q!#3`:!sE$3!#3`'=3!#3`5^!#3`$a!#\4%!tv+5IO2Q<uO2S=!u4'!#B8$2S=5Q!'3i%3=KS=6!tK+!&hV%Q4cO3S=7O2!{%~!{%-Q!$J=q;P!$y#g!#4b2HO2S=8O3S=9!{\'=:Q<z!#4pDS=;Q1!&9&&;UO!%TU01!t%&<O2S==Q<|!#4}0S=>f0!{b,!%vN~!%vN4:NQ=5Q=7!xw~!xw/!$nPB!w|@=8Q7sQ<y!$D;&!$n4:=5!%?iC=?!s/$!vflg03>KS=@!|x,IQ3{!#=x~!#=xp=:!#8+I=A!#=;+==!#7r5=BQ!#<t~!#<t~!#<t~!#<tI=9!$Kn&cO2S=CO3S=D!#I\V=E!#<t1Q=<!s{$!#I]:=FQ!#<b~!#<b4Q3~g03?`S=G!%w9&!%Y1$=H!u$$!/i}&!v#$I!&hD+=GQ3!&3o$3@:!s`+!sU'5s!%EV%9oO<S=J!#5-~!#5-j60Q7sQ=C!#5-C!%MqD=!w/%!#AOo!'@u&5I!'@n-1|Q5IQ5KO2S=LO2O2S=Mp+03?f1g03@\!s[-oQ1<f1O2S=NO2S=OQ1mQ=NQ=LO2S=P!#;s$!s<+!s~%1c!#gQ%=QQ8CQ=OQ=P!sJ4!%&^,cO1S=RO2S=SO2Q8EQ=OO1!%'4@=NQ=!&-0&=NO2Q=LQ=S!%NF9|!%NFE!%@c$!&-,61|!&-,8!v`$I!',;&IO2Q5KQ=RQ9pOBO<O6f0O4S=TQ=Q!&w644:!#b\%=UO!''V,=UO1S=V!'H{'!#^=gF!#bp&1!#^:,F!#^:9H!#^:&=W!$%\0!#DL>!#6Y5!&;D,!#DOP!#?&@9Q!&#O-!#7:A3Q4_Q=DO!$V^3!tIW!$WT%!tIO;O!tI+!$/}H!zn'!#ET$|f0!#EQ%X!$]B$mf1Q1|Q=X!|o+!sQ%f1f!#yZ%2!#F/$3\!sE%!$-L4f0!~/&DO2p,1SfB!#[RBS=!$dP$!#4Cki2\3Hx!#5a$\!|`&!'Mn%O8!#yl2!#Ns%!u}%ZO2Q=!%H{%!#M;&Q!#M6,1MQ=ZO1g03ACQ1OQ<[!%0`%S=[!#MM%O2O2e!#O71<_O4!#Ob4`O3S=\!#Ob;!sE$]!#Ob+]!#Ob5ae!#|B'g03AcS=^!ss/!#v3$!sv$O2S=_Q<YQ2bQ=_Q<]!s/'`Q2hQ=_!$|<$S=!tD$aO4S=beQ=bg03C2S=cp,2fxQ22g03DDS=dQ7FQ2bQ2`Q2k!s/34c!s/3!sA0hQ!+dP$!t>%e!s/'fQ2bQ1?Q:iO1Q5SQ:iQ7!wZ$g!s?5!%eX+=h!s]6SO2S=i!s?/!sM8Z!#pQ%!s<%O1O3S=j!t[%k!s,%lQ:kQ<BQ=ap+04;Q!#s<^8!#s<J8!#7^&mO1S=nO2S=oQ!#s<C!0Fr$=pQ!#s<:8!#s<4=q!u]%r!#s<2S=sQ6n!#s=$Q2!-bD%49Q2Ig03ETS=tQ6tQ67O1S=uQ2b!wZ$v!+q1%!s4+!/7,'=v!s<&:e!sE,3zO1S=w!s7-{O1S=x!s7-|O1S=y!s7-}O1S=z!s7,4!t+${!s7&7V!s/'E!s/4A!s/%g03FcQ5B!xk$S=|!tf'f!sz'!&\_%!s48vQ6}!s40~!s4+!t-'Q6vQ71!sK/72!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=O1Q2h!{c%3!s$AS=}O3S=~!sLB>0Q2bg03H1S>1g03I=!&^A+!%1F$hQ>!|x%>2Q2{Q7YO1S>3Q!$%S$!$'H'!$'7'!$&~'!$&m'!$&\'!$&K'!$&:'<>Q!$&C12|Q;3!%2e$!s=0!#J2%!sB73!s=:z!s=9{!s=9!tF93}!s=84!tA942!s=86!sT96w!s=9x!s=9y!s=9!u\96!u\96!u\96!u\96~!s=870!s=9!u\97!v2973!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=%<?!}=A!s$GS>4O3S>5!s:/!t>$UQ<X!s/'\!s/'_Q2hQ<U!}o%6O3S>7O3S>8Q2h!#?G%<UO2O1S>9Q>6Q!$6j%!s%$:iQ1^O2S>:Q46O2S>;Q:iO2S><Q4kQ!s4$!s/$:Q4!ua$!sV$!#3<$O4!#h[$7ZO4S>!~D$!s\EEO4Q42O4S>>!&k[,>?!sdFEQ5B!tB+SO4S>@!s\H1J!s\&S>A!tB,!t?I=!t}&Q7HO!#5u$<!w+%B!wl%C!wa$9S>DQ:LQ48Q4hg03JIS>EQ4T!%Kc$2S>F!t,$!s9+Q!sU$O4S>GO2Q1FQ>Fg03KXS>HQ22Q!#CE$4cQ=fQ=lg03L_S>IQ2G!#@}%!#?w$=sO2Q=aO5Q!%Lt&8Q>GO3dQ4dg03N1S>JQ16!'&I$6f1O1Q1!%DT$6f2O1f1f0!%Pn'4of3!'zg$o!0Aa$O3S>!+#+%!sI,!%%g$!s/$!%in$!ss%3O1!sA$!'$=%S>LQ>K!sB&4O1!t$$!sB&g03NO!'w<%3f0n20!#GX&12!s-%0i2]2b!#J2$]i2^2b!&jx$^!#Sx$S>MQ!uM4>LpB112]!s+$^!s+$DS>Nf0Q1<Q2HQ1MQ2GO1S>O!'En&!w=&!uM$!sK%!uO$Q1<Q>OO2O3dO4i2_1!#LI$_S>Pf4f3!u/&L!'-%+1kg0!xv$Q!$9v%<!$9ve9!s6,!#E`@!'o[$2S>RO1S>SO2S>TQ!#E`C!s\$S>UQ!#E`:9!#E`4>V!{U%W!#4V2!$9v0>Xg03P>S>YQ>DO1S>Z!yz%kQ2_!#Nk%!0Jg$3QHS>[g03RVQ:kg03SdO2S>\Q>ZO2O2Q2kO3S>!',;$!0M3$f!u_$^!%RP%>!s5%_O3S>`!#RB,0!wX%TmS>a!#N#%:Q>XQ>DO4!'2j4<!#G_%:!'>E$>b!'>\'0!%M[%!uG$V7S>c!uG&dO2O1g03W?S>eQ>X!se$g03XLS>f!sJ&gO3!'D$%O!'0s+2!+b_-1kQ!yH+=!yHf:!yH9=VO2S>h!y%E!0a[$>i!y%<:!y%6!#NI$>k!y%BlQ!xt0!xC+!x:+?!x:%mO3S>n!x:2Q!x5+;Q>l!x5:=!x5&;!x5&o!x55lQ!x$%Q>eQ>l!sv&!wn9!'9>I?!tC&=!tC&p!'>'Y4>!'9>'<!'>'I4<!#Rl$Q!'>'>_!wk%q!s?-!'99,!sh-!'99:!%Gc$>rO3S>s!w]/O!$O41!vW&!'=[1!{K1?!{Kf<!#5mJ!uS%2!#5q$t!{dE!sV$S>u!{d<<!{d6v!{d%w!{dBx!{d=>rO3!{U<=Q>x!{U/>p!{;5x!{;/!{p&!{;4!wM0@!wMf=!wMK=!wM/y!wME!sV$S>z!wM<=!#hg&>{!wP/|!wP%}!wPB~Q>Zf1!wP5!{W+B!{W$?0O3S?1!w_<>Q>~!#469!,{D%4!,{D$S?2!'P{,!wy&~!wy/~!sv&!wy1!#4-I!/GR%4!/GR$S?3!#4-Z!/G='4!/G=J4!/G=9!#3s:@!#3sDE!wB%4O!'JMT!{C+B!{Cf?!{CK?!{C'S?5O2S?6!{FE!sY$S?7!{F<?!{F'?8!{F-?9!{F$?:!{F@Q>Zf3!{C51Gf6!vy%;Q!v|3!{=0A!vc&C!vcf@!vcK@!#3$,?<!v`E!sV$S?=!sG37i!vN/>!vN%?!~nA?@!}|/?3!}b+4!}b&?@!}b-?@!vC%!}b3!w557!w5%A!{?&F!s5%B!wA>B!wA&D!wAfA!wAKA!z~,CO2S?D!wDE!sY$S?E!sG3!z~+!%bJ'?F!wV/G!wV%H!wVBI!#6T9!--F%4!--F$S?J!wp+5!wp'I!wp/I!sS%!wp0!#6RI!#jg&!/N,$S?K!#6RZ!/Mp'4!/MpJ4D!#6RPD!#6RD!/M4Z!{729!{$%L!s|&H!s5%M!{7>!$h}&G!{7fD!{7989O2S?N!zs<9~!zd<D!zd+O!zd/P!zd%Q!zdBR!#3</K!zJ+8!zJ'R!zJ/R!v,%!zJ1!vI/F!vI&H!vIfE!~ZKE!~Z,SO2S?!#V2E!sY$S?!#V23<h!vb/!#U{$?!#U{A?!#T=:!-5<%4!-5<$S?Y!v|+9!v|'X!v|/X!sS%!v|-!~FJ!/QH%4!/QH$S?Z!~F[!/Q3'4!/Q3,S?[!~IAH!~IQH!~IE!/PRZ!zF+H!zF&J!zFfG!zF99EO2S?\!z&<9C!s83;s!ys/]!ys%^!ys@!}T0Z!yV+<Q!&,q-K!u[fH!|{K!+gx&?_O1S?`O2S?a!uz<!|~+!s\$!sD3=W!v-,!v'%b!v'@S?c!|=/c!{Y%!|=0!|$3!-:{%4!-:{$S?d!va+=Q1M!$#8$?eg03YUS?f!sP%5Rg03Z]Q3!/t%,S?gO3S?!,\R$O3S?i!&b?+!wc%!t$2!wc+L!wcfI!wcKI!#EW-j!w]E!sV$S?k!sG3!#9S'I!#9S'l!zz/!'c:3!wr6nQ=u!wr+n!vy%>2!wr>M!wr&K!wr&!#^5+>Q?eQ!we%KQ5RQ!wS%p!sp&!#3+$ef0O1Q?iQ>MQ!#jI&68Q?e!&Vh&7!#jA168!#jA'?e!#jA%!#j<%?q!#>m&H!sP$7!1I8&<!sm$dO3Q?eO3S?rQ6=Q1=Q?eQ1=!uH5!/ZB%4!/ZB$S?s!uH+@f0!uG&M!uG,!0:6$O3i2`1b!yt$`!'}m%O6!t'5N!t'&L!t'&u!t'+?!uo$!t+$L!t+,v!vM'!vd$!#8gQN!ty$!sx$O<g03[ZS?w!+]VW!v6$!sy-!{e'5If0!$DC5M!#3u&x!$DC-?xO1S?y!$DCpY!$DC6YO!$DC8[!sS&!$D@L!$Sp=!$CgB85Q!$`P'!$Ak@!}|$!{K$=XQ=XO!&bg%!$_u$!&bVBS?z!s/$!$N'lA!y~SO!zv&N!zv,{!#?x%!-F2,S?|O<S?}g03]6S?~!#AZF!/\w%4!/\w%!#AWY!/\_'4!/\_J4P!#ATP!sU$S@0!#AW@!/[~UfBQ?~!v?>R!v?&P!#3V$@1!#3V'C!+2y,@2!vVXQ!vV+O!vV/S@!v6%!1G^9CO5S@!&Gy,1GfC!&IQ$@5!w#,O!vP%6!tg&!sP-!1GH'@7!sA3!1G:5@8!sK3TO2S@9Q!#n=+@:!sI3XO2S@;!x,,!t[&!,Cb%6J!sS,DQ2ZO2S@=Q2]O3S@>!x'%S@?!xQ01Gf!#as$@@!xZ&T!s5%A!x]I!|O&O!|O+@BQ:N!x]5Q!x]&O!xF&C!x]+BQ68Q@B!#=>&!x[UP!sd$!x\$N!}k-@DO<S@E!x_?BO5S@F!w&0B!x_&G!x_,N!w&%HO3S@I!sS3PO2S@J!xe&K!sD3RO2S@L!xh4M!sN3!xh$N!xh/O!sI3!xh$P!xh,!td&QO3S@R!xk3C!xk&S!xk&T!xk'U!xk3D!x\%V!xk&S!s5%W!xk1S@!tL$YO2S@!s~$[O2S@\O2S@]O2S@^O2S@_O2f2Q:NQ@EQ@_f0!s1$FQ@^Q!&U2,fBQ:OO2S@`!&Ty,S@a!ud2:QO2S@b!&Tk$@c!v&3eO2S@d!w;&e!sA0gO2S@f!w84!s=$!y+$i!#Az%!uf%Q!t]$!s6$FQ1=f0!te-!#AI$S@jp+04LQ@`f:Q:OQ48!$&f$Q:OQ2i!{r%S@kO6!ug$cQ@h!t03Q!t02R!t&,lp+04KQ@bf:Q:Q!t&-Q!t&-m!t&&eQ@gg03]PS@nQ1=Q@d!#Iq/Q!#IqeN!#IqJN!#A_%@oO1S@pO2!#ItDN!#NS6!#@p'N!#Iq&@q!#Ne0!#In@@rg03]nS@sQ>0!y0$O2O1Q1Vf>Q2eO1S@tQ48!wE$!t'$uO6Q@e!wh'V!w^0V!w^,vQ@u!|W&eO2f0O6S@wi2a1ApB212aQ!wH&f!wH&@rQ!tP&g!tP'!z@-f>Q2gO1S@x!tZ'!z]/2S@yO6Q@g!td'!sC-!zX3!{:,!tx'zQ@y!tx&g!tx'{!ts%!%UY%@Fe!yU$IQ@]!zY22N!zY1@6!t#'p+04HQ@Gf:Q2N!zV,2N!zV-|!zV&KQ@\!t#3PO2Q@vp+04JQ@Jf:Q2P!sl-P!sl-}!sl&MQ@[!sl3RO2Q@zp+04IQ@Lf:Q2R!sl-R!sl-~!sl&OQ@Z!wc'N!wc4T!wc+Q1_!w^%TO1SA0!w^+!$Y/&A1O6Q@O!wY+!$RH$!wT0!#7R%!vN%QA1Q@9!wE$A!%#h$a!t^$RQ@Y!t^&1GfB!&c'%2W!1q[+2W!#OI$2_eSA3O2SA4!u-3A3!u-,!+d#$@qO2SA5O1SA6f>QA3O1SA7!u<&A6O2O!+Gr$=QA4QA6O3!u?,!+dh04O!#Jx'SA8!uY1@!'/g&`!&r8%!sX,!#In%=Q1Mf0O1!sQ,4!tR&@<O2QA8f^O6Q@;f0O6!v3-UQ@XQ6Jg03_8SA9Q@T!#NI5O!#3h%A:!#NI-A:O1!#NFp[!#NF6[!#NF9]!#NF7p-0Q!$tpB!%rY:!&z\89cO!'b/,!'M?82!&zRCNp-0Q6I!&z2'f!$&v-Nf0Q9^f>O!%/W%SA;i2b!'YC$7!sl%bi2c!s7&!+lo$ci2d!s7&!#O=$di2e!s7%8!$gv$ei2f!s7&!#Oe$fi2g!s7&!t7%gi2h!s7&!$io$hi2i!s7&!#X`$ii2j!s7&!'[+$ji2k!s7&!u[%ki2l!s7&!tx%l!s+$!#On&2i2m2Hc!uz$m!#A$$f<f1g03_WSA<f1Q2iQ2jQ4df0O5O2i2n2Hr!sU$n!s+$0SA=!%dy2!s$%i2o4HDI!uR%oi2p4HDI!uq%pi2q3Hms!s3$q!s+$_i2r4__r!&:Y$!t0%qi2s4Hinv!s4$s!$u0$n211100001012!s/$0!#a#$_i2t3Hf!sa%t!sSEu2H!%w|$u!sRC!s+$!,B?%n20!sL-123!sL$212Ci2v4Hsok!s4$vi2w3Hfb!s3$wi2x3Hv!s3%xi2y5Hpin!ut%yi2z4Hsc!vE%zi2{4Hsc!sy%{i2|4Hai!xZ%|i2}3Hai!s3$}i2~4HIN!sO%~i305UINP!sl$30i312C!zF$31Q6Hf1O6i322Ef!s9$2i332HzpB0133!,1{&6MO1Q54!#A0'1cO2SA>Q56Q1dQ1fO2SA?!s4+!#oe8!+QT$!+Pe-!+PK?Q6ZO1O3Q!+OQBf0Q1d!&xt&!&w`&0!#CQ%2!#CQd3o!#CQI!+O+$O2SA@O1SAAO2SAB!s`&6W!si,!,/F5!s`+C!#Cr1!+P$%AD!#Cu:!tl$!$=j1AE!#CuDAFO3SAGQ!+G|&!&z+,!+F{7vQ7PO1SAHO4SA!+Gi/Q7JQA!+Gd-AJ!sg1_!+Hb%7QO1SAKO4SAL!sg4K!sg/MQ7aO3SANO3SAOO3SAPO3SAQO3SARO3SASQ4;Q!w,%T!#9P%!w6%U!#:on;!#Gp&A!++p0;!#:r0>{!#:c0SAW!#b-;7vQ!+@n5!%u7~!%u75SAXQ1lQ7zQAF!+@i$AY!s4&!+@i30!sJ$!+@i,AGQ7IQAR!'4'+0!+@i%ABQABfG!#@q%AB!#@j&!#LqC!/P:%SAZO1SA[O2SA\!'\H,A]QATQ!xIhAVQ!wc>86Q88f0Q?C!t},O!%FD~!%FD3SA!~8$AB!'73$A_Q8=!s4%!'I0/ABO2SA`Q1m!sQ,aO2SAbQ1kQ!s?,!xI$cO2SAdQ8CQA`QAa!s+$cQ8D!s/$`!'I6%A`!'I6D!xN$!#qL%AB!+<c&!'8+&Ae!wll!'8+-!}C+!$G['Af!}C0=!}C1?8!}C3gQ!'8j?!&6HD!+4X9!'n<&2Q8q!+3M-kf7Q8nO4O4SAh!&B_~!&B_&!'B}:!+1MP8v!++O%5GO2SAiO3SAj!&R24Ak!t]Z!%Q}E!+2h%!&<>,AlQ8{O7SAm!tD~!tD$11Q1SO!+2K,AnQ90O7SAo!tIC!w+F!+0L+4O2SApO3SAqQ85QAj!t>+r!uYz4_QAp!#t3&95O7SA!z3,99O8SAt!+-]R!s+$!&@CSSAuQ9Bf0Q:>!&=c@~!'po0D!'po$\!'pt+p+02Dp+048OBSAv!to$9!#6M,!#7O|!'B,Y!#Xx$!+%S,3!#bBe0!s6+A!$4=&6ZQ!#E>=!#<X+wQ!#E>0!+mH%AxQ!#E>15x!#E/-y!#E/Ez!%o7$A{!+%\DAz!+%\>!#?a$I!#?a0KQAQ!#>M~!#>M+!&Sb@!#8X89R!#8X,9P!+#j1A|!#8]~!#8]AAlQ9TO7SA}!sg[nQ9VO7SA~!#3D+!'~AgSB0Q!'|W:!#Bi-fAfOp+01]p+021O:SB!'d~~!'d~4!'T[-AF!'|W'AF!%=},B2!'Tk1!{'%K!{'0AIQAP!#Gf/?Q3{Q6WQ6W!'ja+!+x[$!t?$6Z!'ja,!#G2~!#G2+9|Q!'i;$!+xK&!$S<$B3!'i;~!'i;9W!'i;+W!'i;3WO2SB4Q1m!sN'SB!-R3%!s<+9jO2SB6!'i;$B4QB5!s+$6Q8D!s/$4!#G'%B4!#G'D!wk$!$9Q&W!'i;2!wbS!'i;FAfQ!#FB$!wn/!'i;}:4!&fy0!'g5EB7!v,$\Q!'fi1B8!yX/!&6$$B9p+04!%m40!#=K~!#=KASB:!#=NFA{!'wnDAzQA!#:lAA!#:l0AJQAOf3!#3`2AHO2Q!#3P8AJ!sg1LQAN!'`|&!#>a&1^!uH?2Q1Mf1!#=,<!#>w81!#>w%B;!uU/!#4@$SB<!#4{-!tV+42QACQACfD!#Ui&C!#5%+Aw!#U8,B=!#U8~!#U85!uN+!#5+%>!/mR-!y7$!#UG~!#UG-B?Q4~QAC!#Tt$B@Q8=!s4%!#UG0CO2SBAQ1m!sQ,BO2SBCQ1kQ!s?,AO2SBDO2SBEQ8CQBAQBB!s+$DQ8D!s/$A!#5B&A!#UGECQAC!#UG&C!#UG2BF!#UGw!#5E'!#TaBQ!#Bx-!+EV2^Q8b!+E54BG!#5u'!&p&D:!&gTD!&o`N!#PKW4Q4_!#T,+!#DJC!#O>0O8SBH!#B}fI!w766A!z\+f4O2SBJf5O2SBK!zO$Jf7O2SBLQ1mQ;!/}$$Q9Z!{6,!+Um$mQ9=!+TXJ!%`E'!s+$!&qb6BM!#Dq8!~J+!#9v%N!~J,fe!#Pa/45p+046O;SBO!v>$!#Pa~!#PaH5@Q5AO6!#:AJ_!#N/DAK!#:AAL!#9X0MQ7a!#7Dp!#_U>!}~3fQ!+P5'SBP!sE&BP!~2,O3!#`'B!s<66Q8iO4f6!#N\-f1!+P{?8l!sU23!s4/!#3RB!%jm@!#\o'!,$v$BQQ85!%vD+SBR!#3mC!'|hUAp!'|h0BSO6SBT!t9Bg03`hSBU!t#8BSQ8tO7SBV!#QZ\!$'%98O6SBW!#5YD!#Qr<8u!#6?O!t-Q!#bEE!#_j'SBX!#c[$BY!t<Dm!w-;!s_'BRO8SBZ!#T@/SB[!#`^-!#``e!#`Z0!#jL>FQ!,Yq$cO3SB!+Sg%f4Q!+&o/SB]!,Lf+!-41$Q!&yS$2O!%r#'!+fh%SB^!&z6&B^!&z6$l!&y}%SB_Q!+ge$>!$`p&f:!st$SB`!s6,c!$Gh&!#5c%9@Q!++M8!s+M!#:&<!&zo-!&zi/f!&w'$!#Ly&!%81$Ba!+,U$Bb!#:V6B!0ja'!#:a+!s^&c!#:a,>fAfVp+01Yp+01mp+03op+042p+044O!$A]$!#:g$!$,8$!$/i$!+Q0$!y'%!-Mk$g!s+$!'>'$!$+t$j!s+$!$-0$!$26/!#Kw3K!#Kw<M!#`N0OQ7`f!wR'!#ym'!+Dh3!#Y,$O!sb1!+Dh00!+Dh%ADQADfC!#K&&D!zF+QAx!#Y,~!#Y,??E!#Xv~!#Xv8AD!#Xv'!s1$!#J`0DO2SBdQ1m!sN'SBe!|g&!s<'!#Xv$f!#Xv%dQBe!s+$fQ8D!s/$d!#JZ&d!#JZEDQAD!#JZ&D!#Xv~!#XvN:7Q!+>}$!+7T%!#W'~!#W'Og!#ChI!+?$CAz!+?$>!|e%T!|e1UQ7^!|,~!|,/:<Q!+<&&?E!'H&$?Ep+045!$/$~!$/$5Bh!#fM3S!#4r;!+<&-AG!+<&20!+<&/7!#Z+&_Q9b!vtr!+aerQ!+=c1:AQ:BQ:C!#U-}!+:5~!+:5F!#w-,Az!&X#$Bi!+:54!|d6!+YY,!|i>W!y@1[Q7\f@!t_GBi!+:QDAz!+:Q>!tO%[!tO1!+:Q,!+[+&B!{M%!s`4MO4eQ!+:o$AG!+:o:O6O6!+8P+!s_$!+9:'ASO3O4SBjeQBjQ!+:i11QAz!+:iaA!s\'!$>='!$>h'AIQ!+:R+SB!%_q%SBl!s/'m!+:Y01QAzQBmO4SBneQBnQ!+:T14!$dK$Bo!+:F=4!$dK$Bp!$dK$Bq!sG52PO2SBr!$dN$Bs!sG6RO2SBt!$dT2Bu!sQ6NO2SBvQ!$j+'!#ei$3SBw!&y#$BxO2SByO2SBzO2!+9f'BqQBz!+9f$:NQBsQByp+03m!s4$uQBxp+03l!s4$w!+:8%k!'4-/SB{!t\,!v0$!$$T+4!$$Te1!$cpJ!#hR'|O1SB}O2SB!%@l&6!$$=&B!&4j%!$$g+!s\$SC0Q!$$g1!$VH'1!$G#4C!$cx7!$$v0C2!+:55Bp!v=&C2Q!+:,4Br!sD,!+:,4!xu$!sD'AO2SC3!sG2v!t'-fO2SC4!sG$!+:'/C5eQC5eQ:hQC2!ze&kO3SC6eQC6Q:NQ!+56$!+4m$!+4R$!+467!%2k$C7Q!'^M'2O!'YK$SC8O2SC!+2C&!,UA';3O2SC:O2SC;!sw1!#Le&!,oX$C<O2SC=Q1mQC<!sx&>O2SC?!s\1!#nG7!,py&C@O2SCA!sk$@!+$6$CBO2SCC!sk&!+ba'!t/%DO2SCE!t/06kO2SCF!sM$kQ;!td$GO2SCH!|_%CIO2SCJO2SCKO2SCLO2SCMO2SCNO2SCOO2SCP!+46-!+hk~!+hk+!'k`'!&rO'4O3SCQpB!#K5~!#K51!ua~!ua/TQ!+,>1!ua$R!tS$!ua~!ua/O4SCS!|F$uQCPQ!+,A'!ux~!ux/[Q!+%g2!+\R~!+\R6!u_~!u_/^Q;_f0Q!'~R,!u_~!u_7O4SCT!xN$wQCOQ!'~U'!~4~!~47!'~U/Z!xZ~!xZ~!xZCaQ;bQ!,qG~!,qG4O4SCU!xL$yQCNQ!'|<'!xL~!xL7!'7g0`!#RT~!#RT5CV!uf~!uf0eQ!'yE6`O3SCW!t[$!xe~!xe3XQ:NQC9QCM!s/$7QC8!xe~!xe7!#Ay'DO!'yH/D!'su$:!~D~!~D~!~DC!'as&!#E',DO1!us~!usGO4SCY!xv$;QCLQ:NQ8>QC:!+v@~!+v@/!$J1=!$IU~!$IU+!$I6D!$Ho-!'vmgSCZQ;lQ!,En~!,En5!x@~!x@3!$a4>!'tv,!$`]D!$^\D!$]`D!$\_D!$[qD!$[$,;nO8SC[O!$Z|~!$Z|$C\Q;r!$Z|S!$Zx<@SC]!tk$!#3a~!#3a/Q:NQC?QCK!s/$=QC>!#9_~!#9_8B9!#9X$!$GN&!#9Q~!#9Q~!#9QLB9!ue~!ue@O4SC^!xZ$CQCJ!s/$AQCB!#9C~!#9C?!$5T19L!$@T7C_!$@T~!$@TW!$?`-7O8SC`!#9lfa!$?^8BKQBLQBJQ!+1SaCb!$>o8!$>`>6O:SC!+F~~!+F~3p+03c!#4I%EQCIQ:NQ:0QCDp+01n!}g~!}g8!+#/$~O2!,5G~!,5G<O4SCd!v%$H!'I|%CFQCG!#7L~!#7L8?O!#hB$?OfT!#7I~!#7I~!#7I@tQ!'|;,?OO2SCe!ue~!ue;!'|;%SCf!%>?2!'%T1!'|='5!#o:e2!s6+!-Zg'C!&=-&C@Q!-Yr4!#mr1g!'{i$Ch!$LU$Ch!'zF9Cg!'{i$Ci!sO&i!sO>@O2SCj!sO&j!'{i9Cg!'{i$Ck!sO&k!sx>FO2SCl!sO&l!'zo9Cg!'{i$Cm!sO&mQ;!tI<PO2SCn!sO&n!sx>QO2SCo!sO&o!tr>RO2SC!'<\%Cp!sx>YO2SCq!sO&q!'|c<O2O2SCreQCreQ<5QCgQ!&n~$!&w|X!&o\+P!'{I$Cs!s@4Q!'|Y$CtQ!'{70O3O3SCuO2SCveQCvQ<DQ!'{''!,{Ez!#r'&!,{3$C!$xX'!#qe7!-PD&CxQ!,z}BCy!'z8$CzeQCzQ:N!'uS+5!uI&!,4zp!,4I+!uI'!,47$C{!uI@!,5:&C|Q!,4%BC}Q!'wY/EQ1_Q<WO3SC~!'x9$D0O4SD1Q!'x9-5QC}Q<]O4SD2!s?6`O4SD!#xD$SD4O2!$f=5!'Y5$<d!$e8'D5!#cx%!'x5$:]O1SD6!{f&:^O2SD7!#8ae!,X>7!#d3Bb!#d3~!#d35D8QD6Q!uf~!uf'<mQ!'rQ6bO3SD!uc%!#;J~!#;J0!$[N%SD:!#5N+!$4u$C}!%&N$D!-}s$O!'ev&D;!'r_/Q<pQC}QC~!'es5D0O3SD<!'=7+!zg$!'=7'!sE%=!'=7$C}QD=!'=74D1eQ:NQD2QD4!~Y$tQ<u!wn~!wn0vQ!'oh16O3SD!v[%!#Bt~!#Bt-!ua~!ua/{Q!'m91!ua$!'`R$!#HR~!#HR0D@!zD7VO2SDA!'m<0DA!'m<,DB!zG,!'m<-!'m--!z9$!'lx&!s1%!z'52!z'%3!#Iz%!'le$!'FE45!'lU0DCO2!wn~!wn/=;Q!'iB-6O!'iB~!'iB:DC!udr!'gRrQ!'gM'5!'gM%!wd~!wd/AQ=BQ!#3#~!#3#~!#3#?=EQ=FQ!~o~!~o6Q3~Q=HQ=IQ=J!z0sK!tyq!'`T$!'`-$<f1Q!'\A$!'dHp!'U;r!s+$!'U47SDD!#Lw/!#6n$5HO2SDEO2QDB!#M@$!#5p61MQDEO1Q!'T}:!#F&$!'T},!'To-!#7K$]!#7K+!'Ta5D3!'Ta+Q!'T\'!s`$!'T?$D0Q=`O3SDFO4SDGeQDGQ!'T-+Q!'T%@!s//!'Sa&O3SD!+H$$!'Rk&!'SX5A!v<$I!s?6KO2SDJQ=!$J[&DKQ:kQCuQDFp+048!#K|_!+Sf6!#K|&!,Mc$DL!#K|?!,O#&DMQ!+Sg4SDN!'Q}56Q2IQ=tQ!'Qp9!'Qc4!'Q['!'QS'!'QK'!'QC'!'Q;NQ!'Q-4AHQ!'MsCDOQ>2Q!'MCa!#T4'CtQ!'D+0O3!'D0'C~Q>7O3SDPQ!'CW'><Q!'Ba'!'B+'!'AWJ_!'@t&AK!'AO4>AQAHO4Q!'A%$O3SD!&e;$9SDRQBmQ48Q!'@n3!s@$O4SDSO!'@n%Q!'@i1DHQDKQ!'@d'Cu!$MM%DNO2QDF!'@d/DS!'@d$Q!'<u<!&y=+!+S'p!+RR+!{]'!+R@$D!&eK'!{]8!+SC&DUQ!+R5ASDVQ>YQDRO1SDW!';u7Q>[Q>\QDWO2!';a&DX!$Ms%!'6D';!&GH$SDY!#ma,!&lF07QDVQDR!&f969!}2&7!&AT$D!&_a+!'-+&DVQ>c!tu&[!&X6&DV!s[%>f!s@&\!';AO!+T[p!+T&+!wq'!+Sp$D]!wq@!+Ts&D^Q!+Se4SD_!wt2`Q!wl0!wO5!'v$$DaO3SDb!wR<8QD`!wR:!0rY%4!0rY$SDc!wR5`Q!wJ-`!sv&\!':mS>b!&O~Z;!&LN'9!$[H'2O<SDdQ!&P%=!'F-$3SDeQ1!/Q^D!'F#%Df!sZ%g!sN-!&PN,!sz+!-IF$!&PN3>_O!&Dy0Di!#e+2O!%|J7!zi1!'INp!'Hu'Df!zZ@!'IW&DjQ!'HIBDk!zW4!'G@3!z=,:QDk!z=/!'Fy5Dk!y{/k!s\&!y{3SDl!vF0!'FLp!'F:+!y&'!'F$$Dm!vU@!'|H&DnQ!'EuBDoQDW!'8e,!~-+2mQ>mO3SDp!vc<;QDo!vc0!&f@+!'8?&Do!vc/o!s\&\!'8?K?2!}X[!25C'4!25C/SDq!}X?!24S%SDr!}X?Ba!sK%s!}I9!sk+t!}I0!'<C0SDu!}>H!'Dqy!'DF+!yp'!'D4$Dv!yp@!'E1%SDwQ!'D%BDxQDW!'7:,!yp+?;Q?0O3SDy!yp<>!uj&!'C6p!'Bc'Ba!u[7BcO2SDzQ!'B$BD{!{[/!'@t,!&De&D{!{[/{!uG%!{[3!v33!'6/&C!#<,$|O3SD}!v?<?!v?&A!v?f>!s6,!$l7@!53Q%!xo%!#tF3!sD$SE0!yV@!si&SE!tA+u!se1!&Q}3!$l^'!/NZ'E3!$la,E4!ws3!ww5E5!#?P9A!#?P%?!#?P$E6!x9+!'6Y&E5!x9-E5!sS%!x90!#4l?J!#4lZ!2>]'4!2>]/SE7!#4l>!2=m%SE8!#4l?3!sK%9!#4l8!sk+:Q!#?77!'=b2SE;!#4wG!{T0LQ?4O3SE<!{H<!'>Tx!'=~'B3!zf7B>O2SE=Q!'=CBE>!~a0!'=%+!'5]&E>!yN/>!uG%!yN1!uc/C!uc&E!ucfB!~,KB!~,'SE?O2SE@!s]'i!sG/SEA!vH7!~0+!sK&BO2SE!&?l2!sC'!&?l38!'+8,SE!&?]EEF!}y:E!}y&C!}y&G!wQ+!'62&EF!wQ/F!sS%!wQ-!}w@Y!}w[!2E&'4!2E&/SEH!}w?!2D:%SEIQ!#J?F!':4$EJ!sZ%K!~-9!sz+LQ!&sg=!2Dq5SEM!~7H!'A-~1^Q!'@t'B9!zG7BNO2SENQ!'@HBEO!yX$SEP!xJ,!yA'!'5u0!'?rp!'?D'EJ!u57!|V+!'?{%SEQQ!'?#BER!{8/Rp+04F!{81!|43I!|4&G!|4&S!uq+=!'09+G!&sI'ET!sp&SEU!'4f1!sa0!vT/I!vTfF!#4iJF!#4i+VO2SE!&M<'i!sG/SEX!w9@!sK&YO2SE!&/f'u!sC1[!s>'!#?v3!+J2&SE\!#4{-]!x&3!x-6^!'5A,E^!wB%!'5A?!1,E%4!1,E$SE_!wK+!'5A,H!x-,!20`$O!'5A/EUQ?qQ!'417!':',@f0Q!':U'!xh$`SEa!'3]2!'?A,!'3C,I!tO,b!sh'!tf$!#6:QK!ui$!sx$O<SEcQ!'3A]L!sw-!z@'!'3A9!0rX&EdO!&cv,EdO1SEe!&cypV!&cy6VO!&cy8X!'3A8!'13tSEf!wqSLQ?p!#;-%!v~+O2SEgO<SEhQ!'0yH!2Q|%4!2Q|$SEi!#<cZOf0Q?|O<SEj!#<T>M!~9%kO3SEl!#<WG!sX&mO1SEnO3SEo!#<Z8!sN&pO3SEq!#<]>Rf!z$$!'oh1SEs!#<`B!'1L7?sQ!'0vY!3qn'4!3qn,SEtO<SEuQ1kQ!'0]-!'0S-L!u`%vO3SEw!sO$7!s+$!'/z,!'/p%!vb'!sX&xO1SEyO3SEz!sQ-!'/x,!sN&{O3SE|!sz$!'/W0!'/N'Q!vb%}!vb3~!vb;Q?vQ!'/A'!'A6,BQ68Q!'@~'!vdVM!sd$!ve$K!ve-F0O<SF1!u:$!'-c,!'-Y-K!uc$F2O3SF!tH$!'-A$!',w-!',m%!ve'!sX&4O1SF5O3SF6!sQ-!',u,!sN&7O3SF!w[$!',Q1!',H'P!ve$F9!ve2F:O2SF;O2SF<O2SF=O2SF>O2SF?O2SF@O2SFA!',H&F1QFA!',H'F@!s/$aQ!''r1N!%H+$FBQ!''Y$IQ@`Q!''?<N!%H7$FCQ!''+$HQ@bQ!'&j/Q!'&e7N!#?peK!#?pJK!#9'%FDO1SFEO2SF!/I}&F4!#?d?!s`+G!#?a2!x%&H!#?a;K!#?a&FI!#?a,FJ!#?aDFKQ@sQDO!'19$FLO2O1Q1VQ@tQ!'&x&@wpB!'&@6!sa,gO2SFM!sa%!'%a-@xQ!'&#&!'%88F3QF?!xR22NO2SFNQ!&{=,Ev!#?a'FOp+04EQ@GQ!'$|,F>!sk3PO2SFP!'%#%GQ@JQ!'$e,F=!sU3RO2SFQ!'$h%FQ@LQ!'$N&F6QF<!'$N2!uq,TO2SFR!uq$F5Q!'$E'F5O2SFSO6QF6!t:&Ey!uI0n!uI'!sX&EyO2!'$>&FT!w8&:NQF8QF;!tN&!'#n'!tN+A3O2SFU!wA&!'#0%FIO2O1SFVQ!'#g'F!y3$W!'#j-FVO3SFX!'#m;L!yj+YO2SFZO1SF[!u90pO!'#s6LO!'#s4!sQ+!'#s&E{O2QFZf[!'#s'SF\!uk,@UQF:Q6JQ!'#q:L!|:']O1SF^!#B|+!s7%_O2SF`!#C#n!#BR&SFa!#C&/X!#C&9Z!#C&7SFbQA!#By$!%q:k!#:k%mQ!&{g:!sM$o!s+$!1@r$!&{P%!s+$!&{H%!s+$s!&z?Gt!sLH!&{3i!s+$!&Z5$!#44$!,&#$!%>p$!#Fn${pB0132!&?Z$f!&,xy!$wG@g03aLSFc!s1%b5!s-&V!&'O&FdQ8_O3Q8a!&-A&Fe!si&!s/9!&-S+O3O3SFf!&-Z?4Q9RO4SFgf1Q9Q!&,[D!/&>\!&,b+FhO6SFi!$y$C!t9V!&-u$!&,g+FjO6SF!&gUZ:4Q9T!&+^\lQ9V!&,D^!&-&]!&+zEBQ!vC+l!&-WG!s=:Fj!s_+FhO8!slC!&1m9:;!s@;!yqF!,1[%aO2SFm!uL+nQFh!+y]/!tI=FnO7O8O8SFo!&-rc!-%_OFQ1^f0Q1c!&-Y-FpQ6@!s5-!%g;$l!&-[%f6!#l^$B_f8!s0+:!s0+<O!&-F&7!&-F$Fr!s6,cO3SF!+Dn%Q1]QFr!&/k+7Q1aO3QF!6,<%!s='8!sl&t!s6,aO!-&PF!s+5!%&+C!s+$!-&P%f0Q!&-Q'3!4k>-!&-T/f>fAp+01S!&-;/!&-6%p+046!-&K/!&-;m]Q1`Q1bO2SFup+03h!+Zr$!0`/'\p+!&j;$!63g$!'2:22QC2O3SFv!'-{>!'-b'!%nb+!%nt'!0NY,!0MU%AQ7NO4SFw!s@,4cg03c4Q:fQ6tQ1hO1SFxO4SFyQ7`O3SFzO3SF{O3SF|O3SF}O3SF~O3SG0O3SG1O3SG2Q4;QB|O1SG3!#@8%B}O2SG4!#;pf!&&N6!$W/'!'-#8Y!%%b~!%%b51lQC3Q!%jQ$!',q32QC2!',q/FvQ7IQG1!%}r+2!',q%B~QB~fI!#Fo%B~!~_+Q6i!&3&,G3Q!vy~!vy'!&W'&!#Q;4!1r>$2O1SG5!',Y~!',Y>Q4~QB~Q8<!&3P$!s1$!&3P/B~O2SG6Q1m!sN'SG7!#5Z$!s<,AO2SG8!&3P$G6QG7!s+$8Q8D!s/$6!&3P%G6!&3PD!x&$!&3P%B~!&W+1!wyl!',J7!+E_'G9!#J\/?!#J\0?F!#JM1G:Q!/?6@!&{O&1mQE[!&>C$G;!%G\?E[QEV!&{Z/Tp+01^p+01bp+026p+02Fp+04:!/~B~!/~B-!s+$!&'OY3Q!&'O'Cg!$uX$G<!&y$DCg!&y$>!~p%I!~p1KQG0!~8~!~8/!&tw=!~//fAfQp!-?H%23!-Ih~!-Ih5!&5M-C2!&tt'C!0`i+2SG=!&5]1!vw%K!vw0AIQF~!#6i/!&tt$_Q6_fH!&tt&!/rM,C<!#6i~!#6i7!&tt3CO1O1SG>!&tt~!&tt9_!&tt+_!&tt3_O2SG?Q1m!sN'SG!04R%!s<+9jO2SGA!#6R%?QG@!s+$AQ8D!s/$?!#6R&?!&ttE_Q6!/q4&6_!&B|2!wbS!&B|FG9Q!#5l$!wn/!&B|1B7QB8f0QEXp!/Z{~!/Z{n!#4u&G<!&r~DCg!&r~>!|q$A!#4j0AJQF}f5!}j3AHO2Q!}Z9!&r~-FvQALQF|!&r~P4!&r~ACx!&r`4!~d/!t5+42QB;QB;!'$`'B;!~j-@!#BU~!#BU?!#l#'!~j&B!#lC+!#BH~!#BH9;!#BH+;!#BH3;O2SGCQ1m!sN'SGD!~t&!s<+AO2SGE!~t&CQGD!s+$E!~t$!s8$!~t&C!#BHE;QB;!#BH&;!#BH~!#BH&!~t+!#Ab=BIQ!&lI:EY!x&,fg!#AA/47p+048O!wn%!#3J~!#3JH!&l7E!#3R-_!#A>D!&l7=!~i%L!~i1MQF{!|yq!%jXA!%]d1Fc!s+$d!0=_%6xO2SGFO3Q8`!#e5&GG!s[3GF!s^-`O3SGH!sS+IQ!0>t742O2!&xU,aO3!sX+J!sX&!t6+!sj+!sAc!s/~!s/~!s/N!ui+G!s/4I!s\d!#jV0!s${!#kS78o!&s&97Q8pO4SGK!0`-0!&s,95Q8j!&rsR!#k'V92!#eK,h!-Xc+6SGL!#f}YFj!#lFF!#f[+GMO7SGN!#mYYBRO6SGO!tzD!&t7BQ!&sk^!#k9G!&sP<{!&sP}BXQ90!t-E!&rQ,!#mIP!wA-GL!#mI[Fj!s@;GMQBR!#li/!'I[&SGP!#lO-O!%z,|!#:5@!#jj$3Q1h!#lg-GQ!#k>+3!&tB%!s3'aO3O2SGR!s8&4!#mJ1GSQFr!s5-TQ1]QFtQ!&u&$4O!%]F&lQ1_f;O2SGU!#mA$kQGUf>O2QB!,hw'_f<O2fA!#m_'=!#lq$GV!s6&<!#m_$G!/17%QGW!tG+!sH&>!uO1!sB']QGV!uX,=!#n/$!s3+!%8N%!#?M%1|f<!0_:$!&v#a!#nLT!-r0Af!&vE0!,#0$GX!%{x$!#Yl6X!#l|%?O!4Ad'!#Iw+!se&!#Ds->f?f@fCfXp+01[p+01op+041p!#o;'!#E2,!#D6$!#oEs!#OS1K!#OS<M!#Ch/FwQFzf!6x',!#jY'!&v]$!sg5Fw!sg1y!&wC%!sg+4!sg&Fx!sg:y!#_R0!&wH02!&wH%C0QC0fE!#Om%C0!}<+Q6j!#[Y~!#[Y@u!#Om0Z!#[Y~!#[Y8C0!#[Y'!s1$!#Oc/C0O2SG[Q1m!sN'SG\!#3<%!s<'!#[Y$]!#Oc%[QG\!s+$]Q8D!s/$[!#Oc&[!#OcD!wk$!#Oc%C0!#[Y~!#[YN!&wW&E[p+04:!#[Y~!#[Yu!&wTCCg!&wT>!#eL$T!|q1UQ7^!|9~!|9/!&wT,GZ!#6b$GZp+047!#xU~!#xU6!#i&1S!#5i;!&wQ-Fv!&wQ22!&wQ/9!&wQ/!vqq!&wQ~!&wQ/!#Z4|!&wQ~!&wQF!#s$1VO2SG^!&wQDCg!&wQC!y@%W!y@1[Q7\fB!~7H^!&wQDCg!&wQ>!tO%[!tO1!&wQ5G=!{M$!s`4!&wQ,Fv!&wQ>!&wS-!sa$!$-d%BQG2O3O4SG_eQG_!&wS23QCg!&wSXFy!s/'wQ!&w,&O3SG`!s/'a!&w/03QCgQGaO4SGbeQG!-a%$F!$Nb+6!$V%$Gc!&w/=6!$Uv$Gd!&w/$Ge!sG52PO2SGf!&w/$Gg!sG6RO2SGh!&w/2Gi!sQ6NO2SGj!$ZZ+!3=c%SGk!%w{$GlO2SGmO2SGn!02A$1Q:NQGeQGnp+0!023$GgQGm!&wK'GiQGl!&wK'!so$!&wK$!02A8!v,$!y}$y!&t35Gd!sD,!&t34Gf!sb-!&t33!uy$!sD'!0/:3!ul%!t$&!0/27GoeQGo!&t,$y!wc&kO3SGpeQGpQ!&t,L4!#z#$qQ!&Y2'4!&t,&GrO2SGs!s[0:_O2SGtQ1mQ:_!&t8$GuO2SGv!sM0C!sf$wQ1mQC{!st&xO2SG!tQ1C|O2SGz!sM$!/,K$SG!sR$|!tC1`O2SG}!tC$`!st&~O2SH0!sM1aO2SH1!sM$a!&sn$H2O2SH!%~C%H4O2SH5O2SH6O2SH7O2SH8O2SH9O2SH:O2SH;!&sn-!%gq~!%gq+;KQ;M!%jD~!%jD~!%jD@;TQ;X!%jD~!%jD5!/yf'H;Q!&sK'!ue~!ue/!&sK4!&bQ~!&bQ6!u_~!u_/!&sK4!&b=~!&b=7!xK$wQH:Q!&sH'!}f~!}f3!&sH3\!xW~!xW~!xWCaQ!/pl5\!xZ~!xZ=yQH9Q!&sV'!&3d~!&3d/;eQ;gQ!&3O~!&3O7:NQGsQH8!s/$qQGr!{D~!{D7!#>M'FO!&pY/F!&md$<!{U~!{U~!{UC!&pY5!-V4$!us~!usD!x|&vQH7!s/$tQG!&7Y~!&7Y-CZQ!/dI:!$Fd/A!$Fd$!$+D$!$A_~!$A_5!v$~!v$/!&jS%!$IuP!$Iq<!/]6~!/]69GyQH6!s/$wQGx!#3V~!#3V8E!#mV%!$>u&!#3H~!#3H~!#3HLEX!ue~!ue@!x`&|QH5!s/$zQG!&7\~!&7\-CaQ!&f0:!$8V>8!#3=~!#3=4p+03e!vD%H0QH!vM%}QG~p+020!yD~!yD8m!yD$[O2!#kG'!yD~!yD;H!&C-&H1QH2!~~~!~~;\!%BB$E\fV!~{~!~{~!~{C!&f&/E\O2SH<!ue~!ue;!/c?7O!&f#5C}!&dN$H!+1}%H=!&a7:}!&dN$H!/s9%H>!sO>@O2SH?!sO&?!&dN:}!&dN$H!1x\%H@!sx>FO2SH!1aK%HA!&bZ:}!&dN$H!2v\%HB!&dN:}!&dN$HC!sO&C!sx>QO2SHD!sO&D!tr>RO2SHE!sO&E!sx>YO2SHF!sO&F!&dNAHGeQHG!&dN$}QCuO2SHHeQHH!&c%/!/hH&DN!%9T/!&a>$HIeQHIQ!&a>-!&0G$0O4SHJQ!&^X-!s?$<]O4SHK!s?6`O4SHL!#_T%M!&^q4!&^]1<FO1SH!/JZ&<!wc$O!}<f!$g>'!1}A'HP!t3&!s>+!$g>$Ce!$/X-SHQ!#ULD!&_;0d!#4W~!#4W5HNQ!vAhHPQ!uc>!&_89d!#4U~!#4U7!$NL&!|2+!#tV$DV!$hX$HR!&_20HR!&_23DV!&_2/!&^|-!{L%!&^n%!s1%!&GD3HJeQ:NQHKQHMQ!&^n'!wL~!wL/!&^n38O3SHS!v<$!z/~!z/~!z/<!&^n3!ua$!%BF$!#;\~!#;\1!y}5VO2SHU!&^k0HU!&^k,HV!z$,!&^k:!z$$!&^k&!s1%!z$5K!z$%L!&^kA7!&^k0HWO2!wk~!wk/!&^k18O!&^k~!&^k:HW!udr!&^k|7!&^k%!wd~!wd/AQ=BQ!~|~!~|~!~|B!&^k$!~l~!~l6!&^k/!z0rK!tyq!&^k->!&^k'4;Q>R!%j7'>S!%j/pE!%j/6E!#B5&;v!#B5-!&_P~!&_P1!#Gv/!#7P$5HO2SHXO2QH!t~$!#6R81MQHX!&_M=!#F^$!&_M9!#8,$]!#8,+!&_M5HL!&_M6!#?i$FO4SHYeQHY!&_?=DHO3SHZQ!&^,1:QD_!&\B58Q2IQDRQGa!&WU:GaO4SH[O!&WU9!t8%!&WU5_!&WU4H[!&WUM;!%`|e!/4%+!/3P+!$Pz&!/3>$H!-6v'!%`Z7!/4A&H]Q!/334!%_h0H^!&R_B=f!sq$_O3SH!&KH<9QH^!&/:9;!w{&9!%p^$Ha!%i`'!&Kb&H^!&#$,H^!sS%!&V{EDl!s:%!&/Z>!tW-!4@C%4!4@C$SH!&S5[!4@-'4!4@-/SHcQ!%rF=!4?>%SH!&S[$!%rCB!8N<$He!sZ%f!sN-!%r@,!sz+gQ!%r==@!x1%hO3SHi!x1/SHj!#S|4!vr$!&SD?>!{Kf;!%iIJ;!%?4&O2SH!-7Q&He!{g@!vZ&lO2SH!&Pj'u!sC1n!s>'!%iF3!,L_'Ho!%iF,Hp!|X3!|\6q!|\=HhO!-Mz<<QHq!|M/H!&To4Hq!|3/q!s\%!|34!wn&!&Kt$!&Rf/!-ld0!tL0=!sV$!&RX,!-hl+!&RX'x!&I{-x!s\&!&RXL!}=-!4B9%4!4B9$SHr!}=[!4A|'4!4A|/SHs!}=?!4A4%SHt!}=?GX!sK%u!}-9!sk+v!}-?!,{S$Hw!xg1SHx!}'H>QQE5!&Q'<!s}3!x@0@!}`&!-dsp!-dE'G!&487GYO2SHyQ!-cbASHz!{Q0r!z'+!%mw&Hz!{Q/z!uG%!&Q$D!-d@~!-d@9!-cm+!#7]&!-c[$H!'CC@!-dX%SH|Q!-c_BH}!&Hj/!-c_+!&O:&H}!vK/}!ub%!&O:K!}N-!4Da%4!4Da$SH~!}N[!4DL'4!4DL/SI0!}N?!4C\%SI1!}N@>!sK%2!}N9!sk+3!}N9!-^#2SI4!}BH!&OT1!~=%G!~=$I5!z4>D!z4&F!z4fC!#;x8G5O2SI!}P+>!}P8BO2SI!-ni&G!&>\'!#;A&;H!#;/,I8!zP3!zT5I9!}y0~!zT+!&P@&I9!zT-I9!v&%!&P@3!&F<+!-_a+!&LW'O!&DE-!%|g%!&LWIE_!zz[!4EB'4!4EBJ4!4EBM!2Rk%I:!$R/0!{$/!st-!#9M:!4D}W!&LH-GQE!#H{/!&B_,!&JZ0!-\-p!-[t'I:!zc7!#5t'!2UF%Q!-[cASI;!yz/;p+04H!&JW5!&Cd,=Q?eQ!&CT'SI<!-Wm2!sQ/!v#/!-\Rp!-[y+!y-'!-[g/!v38!-\g%Q!-[kBI=!&H\,I=!{:$!&H\5!&GJ,!&HB$!&GK+1!&H2'I<!&H2<!&9f+@f0!&9e+!vm$!-Tf3!-Ws,!&H/$!-Wc'!y{$!&:>Rp!&G0'O<!&Gt^!-U,,!x/+5If0QF^Q!&'GgFaQFbQ!-Pf~!-PfHNQ?tQEtO<SI>!&FD>@1!#66'!-Ka%!#5J0!-K+&!#5>C!-0;$1SI?!#5>1!-J9'!#523!-IXJ!#5%&!&Di7@C!&DiZPf0Q@DO<SI@Q!&DW4@H!v4&!&DEBN!uo'A!uo/@;Q@!7'N%!&D,4!-F\2!uo;Q?{Q!&Cv'Ei!|`+!&Cv${!~>'1kQ?}Q!&C'4EkO3SI!vJ$!&Bt7EnO3SIC!s:-PQEpO3SIDQ!&BN7!&Ie3IEO2SIFO2SIGO2SIHO2SIIO2SIJO2SIKO2SIL!&BB&?}QIL!&BB'IKQ!&BB7P!-G6$!&B?$K!&B?@P!-FX$!&B<$J!&B<IP!#8#eM!#Bw8?yO2SIM!sA&E!'$r@!-`w%!sJ'u!s=/SI!-{`3!#WR'M!#WR&I!-{E-IP!#8s2!#8w5QQ!&AgOIQQ!&A\WIBQIJ!wo2!-Cn3H!#90&p!&A#$!&AV/II!se3!-CT+I!&AS1IH!sR3!-C:+H!&AP-ICQIG!&AP2IQQ!&AE%En!&AE+EnO2O6QI!,&{$=QIA!u2/I?O!&AB0IA!&AB'!vh&:NQIDQIF!&A?2IQQ!&A42IOO2SIRO1SIS!&A7+IS!-Ax0ISO!-Ax&A6!vg0<O!&@d6N!&@d5!sQ+!-AY'QO2QA5f]!-AY8IE!&@a/@o!#q4'@p!#q4pZ!#q46ZO!&@98\!&\=8!&@6~!&@6~!&@6~!&@6_i343Hs!y%$3!uc$32i353Ef4pB0135f0O1!4EG'1021112C11!4EG'i363Hn!-;V$6!sSE73Hp!ww$37i383C4!ty$38!3m{+f0O6i393Hp!ub$39!&Az$eQ6<O1Q!4Is-g!#6C$TQ!3le0!s7%3SIUQ1eQIU!yw%!4In3hO!4Ho'IV!sP$VO!3lnI3!5O<%3!5O<36:!-gx&IW!#@=V3!5O8'3!5O8J3!5O8E6L!#QO;3!5O+;3!5O+J4!5O+Z6!ui$a!xO%!3lTV1!wN&!8?T%IWO3SIX!w=U40!w=+!8?H/SIY!w@?!8>a%SIZ!wC3!3lB93n!w3<n!w3K3!w39SI[!w6A!s-$!3lb'LQ1!3lb,m!3lb3BQ!3lb2l!3lb=!6jc$6UfE!&?1$6Q!3l3'6HQ!3kb$]Q!3kb&!3kV&6SQ!3j~$c!%Q@$6Q!3js'6WQ!3jO$fQ!3jO&a!&;/21!#Cq%!-#Ry1!-b@3!,~}+w!sZ'!,~q$SI\!#BrA]O3SI^!-D}?!2@O'!%5#'!2@s'!,,B'!3cA,!3c9+vQ7XO1SI_O4SI`Q!%5d1!&=\'I_!-Dr,Ia!$%?'3SIbO3SIcO3SIdO3SIeO3SIfO3SIgO3SIhO3SIiO3SIjO3SIkQ4;QAZO1SIl!#=K%A[O2SIm!#>jn!/_r&SIn!#>m/<!#>m0E!&D^1SIo!$6N;!&>28XO3SI!#=p$!$6b~!$6b-!-E3$I]!,%~$Iq!s4&!&>@31!sJ$!&>@,I^Q7IQIj!%Da+1!-E3&\QA\!&-U'A\Q!#DD%^QB!3^E-IlQ!wmhInQ!w/>!%zi&E?!&=|~!&=|BA\!%zZ'!s1$!,JN0\O2SIrQ1m!sN'SIs!#i2$!s<,!wd$t!%Qu$IrQIs!s+$tQ8D!s/$r!%Qu%Ir!%QuD!wf$!,JN&\!%zZ2!w]k!%GL-!+F~'!-Cbu9O!-C]3!%n[2jO4SIu!-Cr+Iv!+gd~!+gd'!+c#~!+c#'!%oi@3!-@G0Iw!%h9+:!%h&~!&Uk+!&B['?U!&B[$Ix!$wd??UQ?S!&B[/Sp!-3O%1ap+025p+02Ep+049!&B[~!&B[j2Q1!-?40!,=^pB!3Aa<!,<v+w!sZ'!,<[$SI!1JUAI!->V%I!->VEI!->V?!#9+$I!#9+0KQIi!#8L~!#8L,!&DT=!#8_-fAfP!$~f&22O:SI|!xP$!#<s~!#<s/!%ZS,I]!&DW'I]!&DW,I}!%Zc1!vz%K!vz1LQIh!#=$/!37~89b!wGr!%Zcs!35g19hQ9lQ9r!u,T!%e4F!#:=$!3,^~!3,^F!#30&I!-4nEI!,S'D!y5%L!y51MQIg!%Y&+I}QI}!%Y&/!s[%M!s[1OQIf!3,X'!#DP'!,gn3!sb%O!sb1TQIe!zN0!,gn$xQAx!-3r+xQ!#DP'C0!#DP~!#DP7!%oL&ED!,gn~!,gn9x!,gn+x!,gn3xO2SI~Q1m!sN'SJ0!#DF%!s<'9jO2SJ1!#DF%~QJ0!s+$1Q8DQI~QI~!#DF&~!#DFExQAx!#DF&x!%o=2!}/}!w_2!%o=9?Up!-?s~!-?sR!~$J!%o=CI!,gk?!|b%T!|b1UQId!|&~!|&/!%o=,ED!#CF$J2QEDp+046O!%o@~!%o@@I]!%o@$!#;[9U!vO0I`QIc!#43/!4~#+!&nz$!s0'!,u1'!sB-^!#^X-41O1!#4O~!#4O?!tP%BO1!#4V~!#4V8!v-,!#Q}&!s8/!#4d/!s?+O2SJ!-#T$!sc0SJ4!#4r$!sC4AO2SJ5!#4y$J3QJ4!s+$5Q8D!s/$3!#4y%J3!#4yD!xJ6!#5/%!tm-!#RV~!#RVKQ1!-Ovp!'#-B!-@3-SJ6!0yUD!szI!3&7,!-Q9CJ!-Q9$CQ!396,!-?A1!sM$8!{Z+E!%Ns$8!#8K~!#8Kr!#8&%VO2SJ9!%w2DIzQI_!#8V@I`!#8V0[QIbfA!tZGJ9!%w,DI!,oX?!#6V$[!#6V0!#f6'f9!#7D2I_!#7D;Ia!%w9+I^!%w9:!,mW-I]!#go&BQIkO3O4SJ:eQJ:!%w322QI!,o`+Ia!#hM2I`Q!3&@'J;!%v\02QIzQJ;O4SJ<eQJ<Q!%v\15!%v\$J=!%v\=5!%v\$J>!%v\$J?!sG52PO2SJ@!%v\$JA!sG6RO2SJB!%v\2JC!sQ6NO2SJD!#ra'!,f/%3SJE!%7f$J!s'$GO2SJH!%v\$0Q:NQJ?QJ!#tX%:NQJAQJGp!%vN&JCQJ!%vN%:NQ!so$!#p~$!%v\8J!$EX0!+~Ny!#X&4!4Z$+w!sZ'!4Yb%J!+v9AJJ!%xU5J>!u=&JJ!%xU5J@!sD,!%xU4!wr$!sD'!%xU3!we%!t$&!%xU7JKeQJKeQ:hQJJ!y\&kO3SJLeQJLQ!%xUL!'A?$JMQ!%a-'3!%xU&J!y@$O!s[07~O2SJPQ1mQ7~!%xU$J!z|$R!sM09!yZ$SQ1mQ9F!st&TO2SJU!tQ1w!tQ-V!#=o+3!2|t&JWO2SJX!t&1!zY$Y!t&$G!%x<$JZO2SJ[!z~&\O2SJ]O2SJ^O2SJ_O2SJ`O2SJaO2SJb!2z717|O1SJ!5=L&7}O2SJd!#=he!&<'7!%?<4!%81'!-0/~!-0/5QJcQ!u^~!u^+!,m73!u^~!u^7!%xd'JbQ!%xd'!ur~!ur/!%xd49!xS~!xS~!xSC!%xd49!xT~!xT=wQJaQ!%xd'!us~!us/!%xd7[!xW~!xW~!xWC!%xd7[!xZ~!xZ=yQJ`Q!%xd'!xZ~!xZ7!%Or0a!x[~!x[~!x[C!,m98a!x\~!x\<JOQJ_!s/$MQJN!x\~!x\7!#AP'EO!%{X/!#Pn%;!xl~!xl~!xlC!%{X5!%=}$!us~!usD!x|&RQJ^!s/$PQJQ!v/~!v//!%{X=!$#a/A!$#a$!$#\$!%{X~!%{X5!v$~!v$,!$0BD!,jp,!$/[D!$-o~!$-o+!$-B,!2_d~!2_d&!%~q$!$-3P!$-/<!%~q~!%~q9JUQJ]!s/$SQJTp+01o!#4#~!#4#6mQ1_Q?UO2!#q{'!#3q~!#3q:XQJ\!s/$VQJW!#9o~!#9o9!#cP&!-|Q$!#c_1!#9o~!#9o~!#9o=!#3[%!#iSk7pQ!#h~/!3&FKJ!3&F/6BO2!3&48Jf!#;l+w!#;l,!wp~!wpC!zy&[!%b/%JYQJZ!zy~!zy:<h!$cq$<hfU!#AY~!#AY~!#AY@!%}l%<i!uZ~!uZ;!%}a9!#^h/!,d`'!4Xw~!4Xw/!4Xh+!#`V'!4XJ%Jg!#e8Ah!&#X$J!,dW%J!,dW:Jh!&#X$J!,dW%Jj!sO>@O2SJ!,dW%Jk!&#X9Jh!&#X$J!,dW%Jl!sx>FO2SJ!,dW%Jm!%}d9Jh!&#X$J!,dW%Jn!&#X9Jh!%~^$J!,dW%Jo!sx>XO2SJ!,dW%Jp!tr>YO2SJ!,dW%J!,dW?SJreQJ!,dU$J!xm$<!1]Sc!,dD+X!,dD$JsQ<@!xs%t!xo/SJuO2SJveQJ!,dG0!,a|z!s/4!3o8+w!sZ'!3nr%J!+uJ@!&%w$JxeQJxQ!&%w-6!&&W1!u9_!2kyQw!sZ'!2km%J!$H>AJzQ<YO4SJ{Q!&'W-6QJz!&'p$J|!s?6`O4SJ}!#k0%~!#jj$<cQ<d!2wU~!2wU,<kQ<lQ!3E8~!3E8~!3E8>!&&[$Q!3B+~!3B+7!#3D'!$#e$J!$NE%K0!2V-0K0!&&A3Jz!2V%/<q!%j8+!yC%!2U`%!s1%!%j83J{eQ:NQJ|QJ~Q!&&A'!w2~!w2/vQ<wQ!3i<~!3i<~!3i<>!&&1$Q!3eB~!3eB7!y]6VO2SK1!&%y0K!2RA-K!y`/!&%y9!y`$!&%y&!s1%!y`5|!y`%}!&%yA6!&%y0K3O2!w[~!w[/!&%y17O!&%y~!&%y:K3!udr!&%y|6!&%y%!wd~!wd/AQ=B!~l~!~l~!~lC!&%y$!~l~!~l6!&%y/!z0rK!tyq!&%y-=!&%y-=m!%7k'=n!%7kpD!%7k6D!$w|&H<!%7T/!&%y~!&%y@K!2Z'%K4O2QK!#K1%!#6R61MQK4!&%y=!#>J$!&%y9!#8,$]!#8,+!&%y5J}!&%y6!s`%aO4SK5eQK5!,b:L!27==2kQ!27=0K6!s/'!%aZ$!,bX7!26S0!26o0!,b[$I_O2Q!26R%K8!s,%9Q:kQJu!26R%!,%&%!#JJY!,Y~6!#JJ3!3,C+w!sZ'!3,$%K!%nV3SK;!&,457!,bP%6tQ69O1SK<Q!,bX66tQ2\O1SK=Q!,b`~!,b`8!24Z0I_Q=}O3SK>!uX3!uf3?!,bse!#Rc'JsQ>4!s~%@!t5/Q>8!,bh8!,a{+>QI_O4SKAQ!1{z'KBQJ;!&1F7!s@$O4SKCO!&1F9K7QK9!&1F+J!&1F&K;!1{[4KC!&1FM!,]&z!zu5!sw&!zu&7O1Q!31\%KD!x53!#RA0KEQ>YQKBO1SKF!,ah>KFO2!,ah&KGQ!,\}?KEQKB!%gG'!,\c5KEQ>c!tD&H!%bN&KE!sd%>f!s@&I!&1:C!&5S~!&5S&!w34!2An+w!sZ'!2AS%KJ!w3BKQ!w'0KGQ!&5+?KK!vf/!&4j5KKQ!v^-!,_&$Q!vV:!%@|>>oQ!%DyX4<!%oY':!%DyI!,YH%!%Dy3!11K::!%@\:4:!%@\;!,Y_0!#`a2O!%DU61!1|8~!1{~=!1{o+!uJ+!1{T%KL!ydBM!yd4!1{:?KM!yd/!1zx5KM!yd/M!s\&I!&2C8!&73vHk!vE<!&60+w!sZ'!&5j$SKN!vEBOQKF!&4<,KGQ!&9~0!vE0<QKO!}'0!&5b+!&4<&KO!vE/O!s\&I!&4<KE6!|{[@!|{+>!|{K>!|{Q>!|{<>!%JYDD|O!%yNU!1yFx!1xs=!1xd+w!sZ'!1xF%KP!ya@QKF!&5e,KG!up&?;!up4!yi0!,\NxD!#si<!,[?+!x$+!,Zy$SK!,IOAKR!{b/!,Zb,!%bS&KR!{b/R!uU%!{b3!v>3A!&8}~!&8}C!v>5!1v5+w!sZ'!1uo%K!3LBAKT!~z0!&93+!&5f&KT!v>/T!uU%!v>0!~x@G!~x[D!~x+B!~xKB!~xQB!~x<B!~xE!&4U2!~xH!yZ0LQ!1uN?!,[;x!,Ze+!|r5D!yZ0BO1Q!,Yr$SKU!yZBV!|r0!,Y[+!&4l&KV!yZ/V!uU%!yZ1!&84~!&84$I!|M=!&7h+w!sZ'!&7\$SK!,SsAKX!|M0!&7_+!&6u&KX!uq/X!uU%!uq-!|K@S!|K[H!|K+F!|KKF!|KQF!|K<F!%_xJK!&6vb!1r}x!1rO=!1r@+w!sZ'!1r4%KY!y>@!|-0!,Xr+!&8l0!,Xrp!,XD+!~H5[!u=0FO1Q!,W?$SKZ!{UB[!{4/[p+04G!{41!uY%!&;G+!1j7$9O1SK\Q!,Vx'SK]!,\$2!sY2!&;z~!v49!1pp+w!sZ'?!,ZMEK^QK<!v1+^!zN%!&8o5!&;Q+>QK\!&;|+!{e%!&8o$K]!1h>/:QK!%XK&69O!1h>1:!1h>'K\O!1h>/K_!|x&!1h>%9!1h>,9!1?s$K\O3SK!%{[$=QK\!}N$!tv%!#M[+@f0!&9P,B!&:#&:!&:#-!&;=+?Q6:!&;=,!{6$!#4dQ!,Z+,!&:#`!&:p,!y5+!,Zu&FD!#lR'FE!#lRpW!#lR6W!%}?9YO!,ZV~!,ZV,QF1!&:B?C!#9['!&7Q$!&:B2H!#8cC!&72&!#8W1N!#8WD!&7RJ!#8N&!&:C7!&7b,C!%y@,Ka!td%!,[4$!&9w1Ek!sC%!&9w-!1_u-@;QEp!uL8!9,5+SKbQ!1_^&!&9{2!&7s2!uO;Q?tQ!,Vs+!1r0+B!|\$!1qy&Q1kQI>Q!&9{5vO3SKcQ!&9{1!1\M-@PQE{O3SKd!uC6!:L/+SKeQ!1\6'Kf!&:;3!,Y>2KgO2SKhO2SKiO2SKjO2SKkO2SKlO2SKmO2SKn!&:;&I>QKn!&:;'KmQ!&:;7O!&:;-J!1Z/8!&j~%SKo!&:U:O!&:U-I!1Yq8!sl+p!&:oCO!#9ueL!s6,!&:o-F_O2SKq!#:/;!&:T'LO!&L<,w!sx1FYQ!2%+0K!&tPAKsQ@sQK?!1YC-!&:NF!s^,!1XQ6!&:VDKcQKl!wp2!&:V2EkO!&:V,F!1WF8!x'+t!&:p'Kk!t#3!&:p+H!1WF8!sl+u!&;2'Kj!sl3!&;2+G!1WF8!sl+v!sl&OQKi!&;L2!vX,!1WF1QA0Q!1W/&!1VT-KdQKh!&:{2!sl+!1V+'F[!,U%,[!&:p0F[O!&:p&IS!w%/@QO!&:p6MO!&:p5!sQ'!,TV'pO2QIRf\!&:p5KfQKgQKe!us'S!|T0!&DEp!&D3'!|B5!&Ca+!#7S'!&CCE!wf'Z!wf,!#zi$wf!s<$1SK!1`i&KwO2SKy!w2+@SQKwO3SKz!#B'&w!w5/2]!w5+!#C`,KwQ2]!#C`%2\!#C`1Kw!#C`'2]!#C`/Q@=f0O6SK!|o&i3:2_HpB013:!#7W$f<f1Q!1R`$j!1R`-!tQ$!1RZ&K|!$UY4O!,Uq~!,Uq~!,UqO212!%jL$}!s+$~pB213!&;P$1Q6Lf1!{8%3!vN$!1Pu%6FQA>Q!1PUC!&5U$!&4f-!&4L4!#A,%!&8i$!%Bu$!&3DBf!1PU53n!|d&0!|de3m!#::8!1PU4!9w-%SK}O1SK~O2SL!%ql&6!$,T'!&NJ6!s`+L!t8+u!s@/SL!#f[/!t`-!1P\'m!#H#&!1mPML3O3SL4!,H\\IgO3SL5O3SL6O3SL7O3SL8O3SL9O3SL:Q4;Q!v'$L;!#IR%!v4%<!#Jqn!2x{&SL=!#Jt/9!#Jt0Ho!#Je0SL>!$=s;!&1F8!$eD~!$eD6!&1C$L3!&1C$L?!s4&!&1C23n!sJ$!&1C,L4Q7IQL9!%^d'3n!&1C%L0QL!+\?+L!+\?,!{AB!9~@'O2SL!,,Y-L;Q!x=hL=Q!wW>!1OG'!,Hl~!,HlCL0!%^o'!s1$!%^h/L0O2SLAQ1m!sN'SL!-y=%!s<,!x7$C!%^S$LAQLB!s+$CQ8D!s/$!0xr&L!0xrE!x9$!#;g%L0!%^>2!w]k!0Jg/!0Pp&!&1nu!&1\3mO4f2QIu!1=,-Of7Q8qO4O4SLD!1N_~!1N_pAiQ8}O3SLE!1NT4LF!tRZ!,csE!0oE+ZO!1M6,LG!0i|$LH!tI~!tI%2!9w/$!tI,I!1NY$LJ!&4w_!1N@$LE!s}+K!su+!1M$~!1M$/LL!&4z$J2!+,U@D!&,q0D!&,q$Z!&,v+p+02Bp+046!&4o~!&4oi3oQ!&4o11!#B?en!s6+L!#vz&6!sn+!#Af7!#:,%SL!#LU'u!s@/SL!#LR/!t/-!#Af'n!#AfVO!$fA$LP!&5`DLO!&5`=!#=I%I!#=I0KQL8!#<>~!#<>+!#7G5!1M8DPO4f1QFgO4SLQ!#6|~!#6|ALG!1L~$LR!sg[I!1L~$L!0wt+!1L~iLT!1L~<!,W,0Mp!+{m'!,W,~!,W,AL3!&9T'L3!&9T,LU!%lY0!zn&K!zn0AIQL7!#E9/!,W,$HQ6H!&2+'!7HP$!t?%6S!#Df~!#Df7!%|[&GX!,Vv~!,Vv9H!,Vv+H!,Vv3HO2SLVQ1m!sN'SLW!#D\%!s<'9jO2SLX!#D\%VQLW!s+$XQ8D!s/$V!#D\&V!#D\D!w\$!#v#&H!&2+2!wSS!0rtG!0nN6!,Vv:Ap+04!$l'0!#;G~!#;GeLP!&=-DLO!,Vv=!|b%A!#8R0AJQL6!1Jv1L3!,Vv$!}K9!,Vv-L4QALQL5!&-u&!#<Z&1!,Vv?0!,VvAACO!,Vv<3n!t5,42QL1QL1fB!#Pn&!&0?,LM!#PC~!#PC?!,3n-!#PC~!#PC9!&04+L!&0,3L1O2SLYQ1m!sN'SLZ!~e&!s<+AO2SL[!~e&YQLZ!s+$[!~e$YQLY!~e'Y!#PCE1QL!&/b&L1!#PC~!#PCSQ!#?t-!1If,!0B{D!008D!0BYO!1HIgL\!,Y2<!,^6,fc!#J#/43p+044!,Y2~!,Y2q!#5f/_!#G:D!,Y2<!#4}%L!#4}0MQIg!#35p!#WID!,R}$!,X'+e!07|,!,W{,L]!sP&L]Q!1FTL!#Wx/8o!75?'GKf5!,Qz-!,Q|D!1E4D!,O2D!-@$W!#U2$oO2SL^!6m22L_!tcDV!#In\!,PM]LI!,PM~!#XcGL!5^,&SL`!,PzG!,Q`=!51C-!1Dd2O!5?g~!5?gEB\QB!,L^&6Q1_O3SLa!,MD,]QLaQ1m!&|c$!%GQ&lQ1_f:O2SLb!7,6&Lbf=O2Q;qQ!,No$!,w>&UfB!#x^&f<!t-$Q!,NU'!#iC&f:!sl%!,M^m!,MR[!s+$Y!%T'$He!&MN$L!6,q$wp!$bu%1zO2SLd!#8~6!sK,H!;#F'QHl!,MR/A!-,m&Wp+01kp+03mp+03!,/]$p+042OE!xp$!#9K$!,MKxL3!,MK$!#F$9M!#X=0OQIff!wx'!#oD'!&\72!#Q1%O!sb1!&\7/3n!&\7%L2QL2fA!#ET&2!xy$!t,%N!#Q1~!#Q1??7!#Q1~!#Q18L2!#Q1'!s1$!#EJ02O2SLeQ1m!sN'SLf!}$&!s<'!#Q1$g!#EJ%eQLf!s+$gQ8D!s/$e!#EJ&e!#EJE2QL2!#EJ&2!#Q1~!#Q1N!,LN'!&Wd%!#Q1~!#Q1t!&\7CLO!&\7=!|b&T!|b1UQId!|&~!|&/!1D|-7!1D|%7p+043!#|Q~!#|Q6!#^K1S!#4l;!&\4-L4!&\413n!&\4-3mO1!s0,f@!&\4-!sB%!&\4/3n!&\4/!#4L~!#4L4!#9S$?O!&\4~!&\4>!v-$!&\4/!s8&!&\443m!#bz$h!#<$'!sc+SLi!#4o%!sC3AO2SLj!#4v%hQLi!s+$jQ8D!s/$h!#4v&h!&\4I!xJ1!&\4-!tm%!#SW~!#SWKQJ7Q!&X~,B!%oS$5!#5:~!#5:r!#4q%VO2SLk!&X~DLO!&X~=!}w%!&X~-L4!&X~%>!#6nGk!&X~DLO!&X~=!#3H%[!#3H0!&X~+6!#462I_!#46;!&X~-L4!1IdG!s_%!&Y&'L:O3O4SLleQLl!&Y&13oQLO!&Y&@!1Hi'L!1Hi0!sa$QLmO4SLneQL!1Hi32!&Y&$L!1Hi>2!&Y&$L!1Hi%L!1Hi32!&Y&$L!1Hi%Ls!sG6RO2SL!1Hi3Lu!sQ6NO2SL!1Hi+!2ee%3SL!1Hi%LxO2SLyO2SL!1Hi%mQ:NQLqQLzp!1HM&LsQLyp+03k!s4$uQLxp+03j!s4$!1Hi&i!&Y&9L!1Hf0!2i,p!2hT4!2h6'A!$t9/!sZ$!2gdFL{!&Y#5L!1Gc&L{!&Y#5Lr!sD,!&Y#4Lt!sD-AO2SL|!sG2v!t'-fO2SL}O!&Y,3L~eQL~eQ:hQL{!y_&kO3SM0eQM!6`Z$!&Y,H!&nh$M!=jk$!s8'!&X7$M2O2SM!th%!'B&,;3O2SM4O2SM!6Sz06ZO2SM6Q1mQ6Z!si&7O2SM8!sM0AwO2SM9!st$w!&Xl$M:O2SM!1HY&!&}t'!si%<O2SM!4o7$!&pD4!se%>O2SM!1Hb&5yQ1mQ5x!&YH$M@O2SMA!{D%MBO2SMCO2SMDO2SMEO2SM!s?$GO2SMHO2SMIO2SMJ!&YR-!&u=~!&u=+!&Y?42!#DJ~!#DJ5!u^~!u^/!&Y?3!u^~!u^7!&Y?'MJQ!&Y?'!ur~!ur/!&Y?46!xS~!xS~!xSC!&Y?46!xT~!xT=wQMIQ!&Y?'!~$~!~$7!&Y?/X!xW~!xW~!xWCaQ;bQ!'Yk~!'Yk4!&Y-'MHQ!&Y-'!xI~!xI7!&Y-0^!xJ~!xJ~!xJC!&Y-8^!~#~!~#<M3QMG!s/$1QM2!x\~!x\7!#AQ'BO!&Y-/B!&F=~!&F=<!us~!us/!&Y-5!,3<$!us~!usD!x|&5QMFQ:NQIrQM!'9>~!'9>,!$D1@!$Cg~!$Cg+!$CHD!$C%-!1G8hMKQ;lQ!'U$~!'U$5!x@~!x@3!&[FI!$Y6D!$W@D!$V?D!$U>D!$Ti,!1Fi~!1Fi'ML!&[I$!$TeP!$Ta<!&[I~!&[I9M8QME!s/$6QM7!#92~!#928EA!,[<%!$C;%!#8|~!#8|~!#8|LEA!ue~!ue@!x`&;QMD!s/$9QM:!#8n~!#8n?!1F=,!$='~!$='7!1EngMM!,]_<!$='=4!,]_~!,]_8a!xg&=QMCQ:NQI~QM<p+01l!{g~!{g8!,]_$DO!'U>~!'U>=!u~&?QMBQ:NQJ3QM>!#GU~!#GU9!#q>&!&fl-!#qM'!#5W~!#5W~!#5W>JeQ!&do3!#GU%!us~!usC!x|&A!&D}%5yQM@!x|~!x|:8!9M:$Q8WfR!#;D~!#;D~!#;D@!&do%8X!uZ~!uZ;!,cR;!&ds:!3<?~!s8$wQ!+;KBMN!&dS$MOO2Q1mQMO!&a<9MN!&dS$M!9YF%MP!sO>@O2SMQ!sO&Q!&dS9MN!&dS$MR!sO&R!sx>FO2SMS!sO&S!&cY9MN!&dS$MT!sO&T!&dS9MN!,e,$MU!sO&U!sx>QO2SMV!sO&V!tr>RO2SM!9W4%MW!sx>XO2SMX!sO&X!sx>YO2SMY!sO&Y!,eV@O2SMZeQMZeQ<5QMNQ!&9l^!0ua-!&e90O3O3SM[O2SM\eQM\!&e=/!++By!2BI-!+'zBM]!&dx$M^eQM^Q!&dx-3!tt&!1T\~!1T\%!'TlBM_!,iJ$M`Q!&d?-3QM_!&dX$Ma!s?6`O4SMb!#v@%c!,iJ@!2'>~!2'>/!&bB$!2'%~!2'%6!,ee:M_!${/$MdQ!,ee/Md!&bJ3M_!,ee;!w5$!,ee&!s1%!&Ja3M`eQ:NQMaQMcQ!&bJ'!w:~!w:/vQ<wQ!2B^~!2B^~!2B^?!&bJ$!2BN~!2BN6!y]7VO2SMe!&bJ0Me!&bJ,Mf!y`,!&bJ:!y`$!&bJ&!s1%!y`5a!y`%b!&bJA3!&bJ0MgO2!w[~!w[/!&bJ14O!&bJ~!&bJ:Mg!udr!&bJ|3!&bJ%!wd~!wd/AQ=B!~l~!~l~!~lC!&bJ$!~l~!~l6!&bJ/!z0rK!tyq!&bJ-:!&bJ'!&dNq!&ae~!&ae?Me!&ae$MhO2QM!$[/%!#5m61MQMh!&ae=!#At$!&ae9!#7H$]!#7H+!&ae5Mb!&ae6!#>d$FO4SMieQMi!1DyX!&aE&O3SM!'rl$!&aG7!1Dn0DJQ!&a&$O3SMkQ:kQM[!,e\%6!#FV_!'6R5!1ku'CxQ!'624SMl!&`d54!&`d%!&`\9!&`T~!&`T;AHQ!&`ACMm!1D6q!&`:0O3O3Q!1D$:KAQ!1B|'MnQL!1B|8!s@$O4SMoO!&`,9MjQMk!&`,+M[!%Wx%Ml!,jM4Mo!&`,M!'5[y!1pJ'C|Q!'5;ASMpQ>YQMnO1SMq!&_e>MqO2!&_e&M!0/9$!,jE,9!&8k4Q!&>b-5QMpQMn!,j?67!{H&5Q2!+y\-!&Uj&MpQ>c!to&s!&1o&Mp!sX%>f!s@&t!&`8O!'7`y!1Od'DMQ!'7@4SMu!wA2vQ!w90!vt5:!vtB6QMv!vt:!<W0%46!vt:vQ!vl-v!ss&t!&`FSDc!&A&Z!;64'4!;64J4!;64ED]!$P@0!&A:-!;6$;4!;6$EDaO!&A1T!&kT~!&kT+!1II'D^Q!&k4BMw!z24!&jg?Mw!yv/!&jg5Mw!y_/w!s\&!y_3SMx!v$0!&jIy!,xg'H]Q!&j%BMyQMq!&_|,!}4+2mQH_!}'>9QMy!v3/!&j4,!&`/&My!v3/y!s\&t!&`/KHb!|d+!,vS-!,v94!,uo$!,uU$!{:2!;6l6!,uFI!&hR~!zf$!,D;&DnQ!&h2BMzQMq!&^3,!wm+?;!,sZB!u:%!&gGy!,w%'HmQ!&g#BM{!yF0!&fO+!&,C&M{!yF/{!u5%!yF3!uv3A!5^rB!uv%!1DXy!1DI'D!#FK&!5ai+w!sZ'!5aN$!v;B|!v;/!,vz,!&]h&M|!v;/|!uR%!v;0!|Y@r!|Y,!,uo,!,uU4!,uB$!,u$$!|Y2!;7~6!,ttI!wx0L!&e}@!,td~!,td-HyQ!&bEBM}!zp0!&bE+!&[i&M}!w[/}!u5%!w[1!uQ/!,t,~1^Q!,sv'H|!sA'!5Xe'w!sZ'?>!zKF~!un/!,su,!&[f&M~!un/~!uR%!un-!zI@~!&I1+!,rj,!,rP4!,r=$I!#@86!;7I6!,q{I!&c1~!&c1-!1>a'ECQ!&biBN0!w6$SN1!vB,!w9'!&Yd0!&b;y!,s7'I7Q!&asBN2!xj-N!vi$D!xj1!yL%!,r'+=QK\!1/u%E!1/u&!sS&SN3!,kD2!s^/!uq/!1<0~!wn$!s8'!5U~+w!sZ'?!,YAEN4!&YI,N4!ud%!&YI5!1<Q+>!v6,F!v62!{:%!&YV$N3QK_Q!&XF7!&\n,@f0!&]@+!vp$!&XF3!&`R,?Q6:Q!1:q'!tP%!,u{Rp+04!1<0$!&XF`J!st-!x2'!&XF&?_O!&XF&?`!&XFpT!&XF6TO!&XF8V!&XF~!&XF/!wLRJQEbQ?[O<!&X|>?u!#QUZMf0QF0!#QF7F2!#Q:=F5!#Q51F7!#Q%7K!#7o'SN5!#Q+;!1'O2!#87B!12o8oQ!&YS&!&`pRf0QEg!u{%!12Z:JO1O1SN!,p%%!,m8C!sU&7O1SN8!vI/!12T-!sK&9!vX8J!#;I+!&Zm:!&Ox%!&noLQ?hQ!&Zv+!&dT+B!&dT/!v`VK!sd$K!~G%!#X5,SN:Q1!12h<!<hI%SN;Q1!12eE!5T8$N<O1SN=O3SN>!sQ-!12e,!s}+?!vv6!<iK+SN@!&\K+NA!&\K2!v|%!<iQ5SNBO2SNCO2SNDO2SNEO2SNFO2SNGO2SNHO2SNI!&\T&N:QNI!&\T'NHQ!&\T7L!&\T-GQ@`Q!&\:<L!&\:-FQ@bQ!&[xE!5YYp!5Y-'N!-:y'!,oW7!5Yb%!s\'k!#<g/IO1Q!5XtFNJQ@sQMm!11v$NKO2O!&[eJ!sa,gO2SN!,op%!&[hON;QNG!wF2!&[h2N!540/CQ@GQ!&[N,NF!se3!&[N+EQ@JQ!&[4,NE!sR3!&[4+DQ@LQ!&Zr&N>QND!&Zr2!ue,TO2SN!,r#$N=!,oK+N=O2O6QN!13R&N8!u=/F!#?@'!sU'8!,oK5N?QNC!&[N2!tH+A3O2SNN!w/&!,oV%?lO2O1SNO!&[a+NO!&[a0NOO!52M<J!&K6&NPO2SNQO!52P/F7O!&\'6JO!&\'4!sQ+!&\'&N9O2QNQfY!&\'5NAQNBQN@!&\'8M!|_fJ!s6,!&J&-Ee!|A+N7!|n@J!|n0!&eq'!s=$!|z0!t8,NP!&6~M!ye'ZO2SN!,v2$KwQKxQKyO6QKzQ!&[;&p!&[5$!&Zc~!&Zc~!&Zcd!11V-!%q3{!$ne5!10FA5!s6:8o!%pJ2!&Ij-2!sr;lO4!%q&R!10OD!1/^D!%qLD!,&Z<!1/B]LG!1/B^LI!%q3G!450E!t-9Fl!%ox0!1,&0!$rsa!$rg5i3;4__p5!{R$;!zUCpQFqQB]Q1!$0f%f3O2!1+w'^!1+w'^!0>\&B^!44I$!s0$@O!%nk&!;AW%NS!s6,cO3SN!#C=%Q1]QNS!0>&+9!0>&$NTO2O2Q1]Q!454-!1+~Z!s+/!%o8B!%o+5pB113;f0QLcQ!%nm'!1,A2!#o3+!%np+!%nc$p!>>s&!%nf+!%na,p+044O!,|?$!$:E$!%nfl!1,G$f!1,G5!,tN$!1,G70QL{O3SNU!1,Gb!1,6'FyQIfO3SNVO3SNWO3SNXO3SNYO3SNZO3SN[O3SN\O3SN]Q!50}$L!%X]${!50r6L{!&`H/NUQ7IQN\!4$s/!50r8A]QA^Q!5,?1AbQAdQ!5'Xy!4U7EQLLQ9BQ!4x#~!4x#uMN!$S5$N^!&O>DMN!4uP@L{!&O>/NUQ7KQN[!41]~!41],LTQ9_Q!4pm~!4pmAL{!&Jp+!:^x+2SN_O!41V2L{!&Jp/NUQAIQNZQ!4fVHN^!&B^DMN!4fV@L{!&B^/NUQAJQNY!0rV1L{!&B^$!u99!&B^-NUQALQNX!$]$2!4e=MB=QB?Q!4b+1BCQBEQ!4`E~!4`E@QL\QBMQ!4YR~!4YRzN^!&:5DMN!4YR@L{!&:5/NUQAMQNW!1RX~!1RX,!s%/!&:82!0l>$1O2Q!:H9'SN`!sM:zO2SNaQ!0l6+Nb!sP3!0l`'Na!0m5/Nc!sP&!t'+!sb+!sAl!s/~!s/~!s/E!ui5c!sA4!s\\!0l-~!0l-L!#NR&8!sA'pf8!#O698l!&A$'!sb3!:24$8O2!4`o2!#O=D!0kID!0jUD!0j9f!&A4f!%B4f!&@T[L`!&?A0!sdQBX!4a<:=O!+lZ-!0h^6O!%C~gi3<4__x!sX$3<!#PK:!#6jGGQQGRQGSQGTQNS!&@M/NS!%5n$f!<`y'!#Pd$=O2SNd!#PI&Ndf@O2Q9>!sG,>O2SNefC!sG&efE!#Pj'!;6n%Nf!s6&>!#Pj%!;Y_%QNg!0h>2@!0h>:Nf!#Q:+?!0h>-?!0h>5>f?O!0h>|!#QdN!&Av,3<!#Qv:!1X0$!%79'=O!%79%!&An;=O1QBa!#ci%=!0h[,!4_r1!0hL$F!4_x7!#R<,p+!4ss'!#@B$!#RFr!#EP2K!#EP<M!#?z/FwQNV!0hS-!#Q,'!0hS5!sg$!0hS-NU!#R9$f!0hS,L}!sg&!0hS5!sg%y!#LW0TQIeQ!4X`HN^!&:bDMN!4X`@L{!&:b/NU!&:b%!4Uy1L{!&7~$!#KI9U!sh0!,m410!&7~/oO1!s0,!&cl'!sB-!,m400!&7~/!5=T~!5=T5!tP$A!&7~~!&7~@o!&7~3o!&7~:o!#P0$!&7a,!sc'SN!&7~%!sC4AO2SN!&7~%NhQNi!s+$jQ8D!s/$!&7~&N!&7~K!xJ0!&7~/o!&7~4!#NF~!#NF>!&7~0!4'N%!&pE~!&pEj!#Yd2VO2SN!&7~EMN!,i~>!}w$!&7~-NU!&7~%!4ZXGN!&7~EMN!4ZX@L{!&7~/NU!&7~-8!#462I_!#46;!&7~-NU!0b9J!sa$!&8$'N]O3O4SNleQNl!4Zf4MN!&8$@!0ab'N!4Yk3MNQNmO4SNneQNnQ!4VW7M]!4S^>M]!4S^>M]!4S^>M]!,dz5!4S['M]!,dz9NoeQN!0^Q$M]p+!4SX'NpeQN!0^Q?!4S%$!4Rk$!4R;$!4QT$!4Q>1!}=%!'FS$Nq!#?|+2!&1@&NrO2SNsQCIO2SNtO2SNuO2SNvO2SNwO2SNxO2SNyO2SNzO2SN{O2Q!4K{'N{Q!4FV'NzQ!4A<'NyQ!4;a'NxQ!45l'NwQ!45l~!45l4Q!%jk$!42}~!42}~!42}>QMLQ;rQ!4-F~!4-F=NvQ!4$m'NuQ!4$m~!4$m4QMMQCbQ!3{s~!3{sBNtQ!3x|$!|J$!s/$qQNr!3x|~!3x|8!#<W'!%[?-!#<f'!%UR~!%UR4!us~!us-!%[?6D!%[?,!us~!us>O4Q!3y>6!%Ui4M_!%T8$N!8t%%N!8t%:M_!%T8$N!8t%%N}!sO>@O2SN!8t%%N~!%T8:_!%T8$O!8t%%O0!sx>FO2S!vt%mQ!&E7%!sO9GO2S!sB%mQO2!%T8:_!%T8$!$`R$mQO3!sx>QO2SO4!sO&4!tr>RO2S!=2F$mQO5!sx>XO2SO6!sO&6!sx>YO2SO7!sO&7!%T8CO8eQO8!%T8$_QM[O2SO9eQO9!3vm7Ml!$8<0<?O2SO:eQO:Q!3u&0Mp!%PF$!@z8$!s?1<]O4S!$MT$!s?2`O4SO=!%PF$O>O2Q!3lA4Mp!#y?$O?!%MN0O?!%MN4p!%MN;!to%!%MN&p!%MN7O;eQ:NQO<QO>Q!3fT4Mp!#H2$O@!%HH0O@!%HH,OA!tZ,!3fT<Mp!%HH+p!%HH7O<!tZ%=Q4FQ!3X$4O@!%9w$OBO2QOA!y0%!3X$9OB!3X$?Mp!3X$=Mp!%9w+p!%9w7O=!3X$8Mp!%9w$OCeQOC!%9w=MjO3SODQ!%8{18QMu!3Tu:MnQN!%42;NmO4SO!#a;%!%424!t8%!%425u!%424OE!3P0~!3P0H!3Oy'DUQK!/d@AOF!%$c4!3Nw>OF!%$c/!3N]4OF!$fh,O!w^$7Q!%3&EM!<cW$!3JEB!$]%&!3IV-!3I<4!3Hr$!3HX$!$TY19O!$lt4!3HX~!3HX\D!$Rn&>!+Gr09O1Q!7i}$!xIBG!xI4!3HW?OG!$yD/!/rf4OG!xI/!%5|$!xI5!vB&!%#c$!%+R/!3F@?Mz!tL0!3F@4Mz!$sE-z!s\&!%+GL?2!yS,!3EQ,!3E74!3D|$!3Db$!yS2!>S#6!3DmLM|!%&n3!3BY~!3BYIDzQ!+d%ASOH!$x%/!3BG4OH!y0/H!u5%!%&c;!3B,~!3B,7!+d]'!3AK'E1Q!+d=BOI!uk/!3?y5OI!uk/I!u5%!%&;K?J!zM+!3?2-!3>p4!3>]$!3>C$!zM2!>Uz6!3>CLMrQ!3>5~!3>5IE!%#T&!7T~+!uR+!7T`$!wmBJ!zZ0!3>@4OJ!wm/J!uR%!%&M3!$|4'!3:W5N0!$z[-0p+04C!%$GJ?Y!xU,!39h,!39N4!39+$!38j$!xU2!>V}6!38aTN4!vG0!36s~!36s>EQQ!+[HASOK!wx/!+`&$!$~k5!35X/K\!$z8+SOL!+Y%2!36'~!36'+!+\7'!35F'EZQ!+[oBOM!$~A,OMp+!3438!33q/!+[g-!y#%!$~4$OL!$~42!339$:!339;:Q!33%1EcQEfQ!3,I@Ei!{;,!3+O,!3+24!3'e$!3'H$Kb!z|-s!z|C!3&}:!+Qa'!3&3,!3%n4!3%I$!3%+$Ke!$uB+!3$aW:!3$a0!3#n-!3#Q4!3#+$!2~g$N5!$ri+ONQF:O2SOOO2SOPO2SOQO2SORO2SOSO2SOTO2SOU!2~G,OU!$r@'OTQ!$r@1!2~:0!$r66!2~,0!$r+E!2~,p!2}T4!2}6'!2}#+w!sZ'!2|aFOVQ!$q^OOVQ!$qSWF3QOS!vc'NQ!2|$,!$q6,OR!sH'!2{s/!$q+,OQ!sH'!2{f/!$pz&F6QOP!$pz2OVQ!$po%!2{[$!2{P&!2zw1OO!$p92OVQ!$p-%!2z\$FWO6QFXQ!2xk-!zA$!zS$!$n96!+Tlp!+TZ'E!/KX'!$n&7!2z-%Q!+T9AQ!$m>~!$m>~!$m>~!$m>+!/^W+p!/^PGp!/^II=3Hpn!sS$=!sS$10212`120!sU6!#t'$0!#AB>!#6R%p+03!?T8%3!?T883!?T8`3!?T8'3!?T8J3!?T8M3!?T8@3!?T8066O!<QvB!?S~Wei3>3A!=@]$3>i3?2HO!s2$?i3@3Hs!y?$3@i3A4Hlfm!s4$Ai3B4RD7!s[%Bi3C3C!s3&!z$$38i3D3C32!s3$Di3E3C0!y|$3E!s+-1i3F3C!<eN$3F!s+$0i3G2U!tO%Gi3H4UP!$]T$3Hi3I4UST!6zM$Ii3J3US!s3%Ji3K3FRI!s3$Ki3L3Pz!6za$Li3M3Pza!s3$Mi3N3Pin!s3$Ni3O5Pstr!uH%Oi3P2PS!s2$Pi3Q3MO!s?%Qi3R1T!s1$Ri3S3MZ!s>%S!s9'T3_H9!{B$Ti3U3HGR!s3$Ui3V3_H!$EP$V!}U7!}{/i3W3_H7!sS$W!sSEX3_H6!sS$X!sSEY3_H!$o~$Y!sSC!sF+0!ss;Z3_H!/jM$Z!sSE[3_H3!sS$[!sSE\3_H!#3}$\!sSE]3_H1!sS$]!uwE^3_H!s3$3^!sSC!sL$:!sL?2!sy$_3Hfl!xp$_i3`3HIN!s`$`i3a4HOUT!s4$a!u>Eb5H!zA%013b!u@Ec3HP!#6s$c!sSEd3HHD!sS$d!sSEe3HPV!sS$e!sSEf2HW!sR$f!sREg2HS!sR$g!sREh3Hsp!sS$h!sS=i3i2R!#33$ii3j2Ch!s2$ji3k2Cp!s2$ki3l2Cw!s2$li3m3Hol!s}$mi3n4Hao!x|%n!wfEo4Eout!sT$o!sTEp3Ei!#;,$p!ucEq2Lh!sR$q!sREr2L!v6%r!sREs2Lw!sR$s!{,Et2HC!sR$!uY%[i3u2MF!s2$u!|9H\!sLH!}ZFv3HR!tY%v!sSC!wNC!sl$^!sLH:!xBEw2Zs!sR$w!sxHj!v/Hk!sLHl!x/C!v{%i3x2MP!s2$x!w/Ey2M!}F%y!tRH!#60Ci3z3Hpb!sS$z!syH:!syE{3Har!sS${!sSE|3Hsc!sS$!93Z%!#GR8!{X%}4El!=84$3}i3~3Eh!s3%~!xxD403Ew!sS$40!sS=i413HS3!sM$1i423HRZ!s3$2!t/E32HB!sR$3!u>+0!u>:443Hlf!sS$!;}H$~i454Hni1!s:$5i464Hni!t%$4!#>h$7i473Hao!s9$!;~U$}i483Hs!~[$4!$_<$|i493H!#^4$49i4:2H!t5%:i4;3P1!uP%;i4<3P1!t;%<i4=3P1!sY%=i4>2P2!s2$>i4?2P!s~$4?i4@3HDI!s3$@i4A1X!s1$A!tD$Qi4B2m!su%Bi4C4reg!w1%Co").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pend0_blk : forall regs m X,
  HREGS regs -> getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 12 = zw (ds_last_flush X) -> getr regs 11 = zw flush ->
  (cs_avail_in (ds_strm X) = 0 -> flush = 4) -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  - 2 ^ 30 <= ds_last_flush X < 2 ^ 30 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m X HRG P14 P12 P11 Hai4 Hai Hlf. open_min. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - pose proof (Hai4 Hz) as Ef. rewrite Hz in P14.
    rewrite <- zw_mod in P12.
    pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 64) ltac:(lia)) as Hlb.
    run_open_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
      [true; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    1: apply rank_chk1; exact Hlf.
    1: apply rank_chk2; exact Hlf.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (14, EVar 36%nat)] 4%nat
      [false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpret_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_status X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x110)) : word) m s6u_rom)
           (mkst R (Defl6_2_free.avail_pc X ((waddr! (AddrU.f_deflate + 0xf1c)) : word) ((waddr! (AddrU.f_deflate + 0x150)) : word)) m s6u_rom)
    /\ HREGS R
    /\ (cs_avail_out (ds_strm X) <> 0 -> getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 13 = zw (ds_status X))
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hav Hst. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) C32. sc_cell Hsc ds6u_status C8.
  unfold Defl6_2_free.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in C32.
    run 6%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 10%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 32); (37%nat, 2 ^ 31)] [cs_avail_out (ds_strm X); ds_status X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma d42_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 42 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 42)] 4%nat
    [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d113_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = zw 113
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 113)] 8%nat
    [false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d666_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 666 -> getr regs 10 = zw strm -> cs_avail_in (ds_strm X) = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xe3c)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 11 = getr regs 11 /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hai. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_in) C8. rewrite Hai in C8.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 666); (10, EVar 35%nat)] 12%nat
    [false; false; true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
