(*             (                     ;     speed edition, SUPERSEDES         ): proof only, every sentence under the
       gate (same-load variant round sddv1): each runD in the     OPEN-ASSERT split (symexF_open and ob_sc .. ob_acc word
   for word from the placed DStA6a_B, runD_open = runD with symexF_open, runD_tail = runD's own tail on every goal it
   covered) *)
(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*              (ASan deflate, deflateSetDictionary part 2): part D, setdict's body on the dsl ASan image from the
   first fill_window call's entry to the exits into the tail, composed: the first fill (SetDict6aA.sd_fw), the check
   after it with the frame spills (first_checkA, + 0x3a8 .. + 0x498 or + 0x694), and the outer loop (ol_loopA, + 0x498
   .. + 0x698: SetDict6aC's pieces around SetDict6aB.is_loopA and the second fill), against
   Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). The twin of        's                        /
   sd_loops in the footprint form; the frame's spills are tracked as cells (SetDict6aA.sslots). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA SetDict6uB SetDict6uC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SetDict6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import SetDict6aB.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SetDict6aD () := KReplay.lz_vm "#%JAC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A:SetDict6aA3SRI!syr2SC!vAgFillWinModel5fw_wf00C!wAr9ds_w_size!t$s<ds_hash!t'$!yj25Logic2eq00C8!tEUPropExec4getrK!{8D!|M>1Z!|F/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!w<83and00!s^<2le!vM@1!s`>t!v&Z!{O'em5fp_sp!}Eg6Segs6a8s6a_segs!~Ah!tw&6aA6FW_STK!ugd4fp_S!slY8DSLayout8dsl_SIZE!t\hW!t\cp_windo!{;>mul!y@hPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zZk5fp_IN!t]b5zp_in!#;1e6ZIface7arr_len!#<'r8cs_input!t#s7ds!xE%!#@-q6wf_wsr!xThwf!tlwhsr!s}s5wf_ni!wis:cs_next!zgi!u#4a!u#t;cs_avail!u$v8wf_in!|pY!#=V%6U!#=N'uA5ub_S8!#:9;6modulo!t;o1!ssj8ub!}p$!svs8!svj6ub_hd2!stnpv!stoinp!#4Lc3zs!#FbY6MemRel9!s7$_out!#Q|rLFFC!#Ie7notK!#U$B2!#N^9x00I!ueU4LibA5ExecF7mstepsF!#ONamkst!#J3m7s6a_rom!#X8;4bool!#M;=3leb!#6Dr<ds_lookahead!y4r6sslots!s|qC3TSL!syqB5SREGS!tvsLSL!#G|gmapS!~]`6mapped!#VT@;bv_unsigne!xvs7SHW_!#^-j!#6]&aA3SHW!syg8RtCellsA9rt_c!s0$!s}c5AUB218Ck6aStmt<ck_tabs_shz0C;!t&a7ShadowA4!sso3shz!src6StackA8stk!u_%!x]gDeflKitA6a4rwin!yYr9am_bound!#ZGr4FWAM!wcd!#PL$A8amem_rng!swk:HIGHMEM_LO!#5Kq<frame_aparts!#=u8or!#gvh!#K$2ws!s|xl!#<`r9ds!#]A&!t~r!#Rl$z!u#s>!u#+!#kxk!w+3p!w+t7ds!#_K$!#P$uwmask!y,x_!t$$!#D-;sub!wDwh!|Hxh!xBxhead!xBwh!xBw!#t;'!t'k!u+/9!x$$hif!#`<s=!#vB'!t+k!#4T2ins!|Nwinser!v,t;!#cC$star!v't7wf_look!}7wsl!s|wm!x$t>ds_match_!w%x5wf_ih!u's8!z,%_h!#69ww!~1xigh_wate!#h`wt!#f_wtota!#f_v7wf_wrap!u&s7ds!s~%!#u\`=dsl!#Z5,!#Gn65proj1!t6b;dsl_scalars!sqg!#DU$A!sqb9dsl_prev!sohheadA!#wga;z!vFd!sq'9zsl!#vc%!#Zr^4cell!#e8;3nat!$3%3!sE21C4!#E>%9micromega9SatDivModCZ_mod_nonneg!s,&!#Eo;>pow_pos!sN&I!$4I<!#cc<:pow!t6'!tgBdiv!tg1!u_<4list01I!sw5:ZM!s1';!tX%!wH$!$?-=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!|,=!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!$=p72eq!$>P-!#mP71!t:A=!t:0C!zh<4find!v^E!w%F7!#_<rhide!$;Yrhidden!#4F;8leb_spec!|]<8BoolSpec!$I[h;!tj&F6aK9fwf_fact!#9lV!#ug,3!#asf!#gQ%9s!s-$_of!udg9CalleeF6a<win_shad_rn!#7x,5Lists7ListDef6Forall02I!#<'X!$F>$8sidecond00C!snac_deno!#=aY9!sl%Tac3mkEC!#=D;app!#;$A2!tOc6NoVals!$$9dfam!v'dF0'K!xMi5!snY!$LU,4expr0:!snj3!snj2!snj1!w-j!#:8B2K!$\h?5Instr;branch_!sx$2!thj3!sn`6region01!u6T5!#5sg!#6q$Sym6sh0_rd!#ES?!#AQI5!$/:^3rdnC!z:c2ed!$2:C1!$c2:?!s<26BvBase=bytes_le_to_Z!vF@3!#C_E6!#4sb=symex_read_le!#Tp78eq_ind_r!w~I!$Wi<6of_nat!sF<9mod_small!#C{5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Sg?!#Mw6!#Q,:2!xrD5Psatz06!sOK!sxL5!sOK7!uFN!#O0E5!#CjB1!#Bz_9scs!#B{h=!t^%_o!{~$!#N\73and!t~[!t7,7pins_ok!#Tg<prod!$@kW!#>;60K!t6A1!#87dvv!v2c8vb_goal!#n4f;Lmatch!#xB%b_range!s~r2wb!txsp!txzpb!xOd3vf!{\d8f!xP'!|Mcrg!so$I!#Cxf!#c/<7div_mo!$oG<=mod_pos!$8h$!sMAneg!sM25!#:-$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#3F;:comparis!uWA!sL%e!#8=M3!#9:J4!#8f=3Pol!$uLA!#CAF7!#hM75False!#UFa7flat_ok!#TY<snd!t0`6sok!t/@fst!#G@J>Riscv!sE+8store_ok!|vc>!#FY$!su'!w53Peano2l!#lZ54Znat5Nat2Z6inj_le!#BDA7!#Ef%!#Fx<to_na!#=xc8!#3@%!#_La6acc_in!ska<rng_acc_litZ!#A|D4!urY7!ur%F7accs!y&\!sl'8run_acc!$TYqB4sdCA!xKc;entry!%0s$!|f<6length!u}a<!|#$F!#l4%!~e_9sym!%2u%1!#[1i;!#;]`s!vd$00K!slg1I!v;j!#7u`3run!%6s=N00!$XA@5bv_eq!#9H`reg!}6]!vu+_reg!#Avc6reg!#4mX!#Be0changed!sndsr_pins!v9`5sr_i!#=%ainv!whc4s_pc!sh`9mem!#R,^!v-+_log!#a8U7CatExec6wbytes!#`+RZ_to_le_!sc$!#{#9x01!$aoq9SRI_frame!uh^D!#8i$_!u90!twr;cell_wo_spp!t%ys!t%$!#be:tra!|wb6sr_get".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local], GLOBAL REDEFINITIONS class A *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 200 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** a frame slot through the store to slot 0 (symex writes its address as sp) *)
Lemma cell_wo_spp0 : forall (m : word -> option byte) (sp c : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 200 <= 2 ^ 64 -> length bs = 8%nat ->
  (8 <=? c) && (c + 8 <=? 200) = true ->
  cell s6a_segs (wbytes m (zw sp) bs) (sp + c) 8 v.
Proof.
  intros m sp c v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

End FXG.

(* SetDict6aA.frame_towerP with the store to slot 0 *)
Local Ltac frame_towerD H0 H1 :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (SetDict6aA.cell_ws_spp m s c v); [exact H0 | exact H1 | reflexivity])
      else (apply (SetDict6aA.cell_wo_spp m s c d v bs);
            [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity])
  | |- cell _ (wbytes ?m (zw ?s) ?bs) (?s + ?c) 8 ?v =>
      apply (cell_wo_spp0 m s c v bs); [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity]
  | _ => assumption
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section SDD.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
(* zlib 1.4: the spill area is [sp, sp + 200) (ra .. s11 at sp + 296 .. 200), the frame 304, strm's slot 192 *)
Hypothesis HFRimg : forall x, sp <= x < sp + 200 -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 200.
Hypothesis HFRb : sp + 304 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 200.
Hypothesis H192 : cell s6a_segs mem (sp + 192) 8 strm.
(** the frame's spill slots are mapped (the stores need it) *)
Hypothesis HFRm : mapped mem sp 200.

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (SetDict6uC.OI ds).
Local Abbreviation IINV := (SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation TSL := (SetDict6aC.TSL S).
Local Abbreviation LSL := (SetDict6aC.LSL S).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation sd_fw :=
  (SetDict6aA.sd_fw mem S sp p zp ds ROM RNG HFW HF Hwrap0 HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY AMEMSET ADLERF CRCF
                    HINP HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).
Local Abbreviation oh_entryA :=
  (SetDict6aC.oh_entryA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb HFR).
Local Abbreviation oh_exitA :=
  (SetDict6aC.oh_exitA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb).
Local Abbreviation oh_checkA :=
  (SetDict6aC.oh_checkA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg HFRimg HFRap HFRb HFR H192).
Local Abbreviation frame_aparts := (SetDict6aC.frame_aparts mem S sp p zp ds HFW HFRap).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
(* a register goal at a run's end: kept, or the run's value *)
Local Ltac reg_goalD HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

(*             (    speed edition): keep only the Z-arithmetic facts before a whole-context lia / div_mod_to_equations
   (           's speedfix_d6a form,                ); the 11-15 tactics stay the fallback of each first [..] *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
           Z.div_mod_to_equations; lia) ].

Local Ltac sc_close :=
  lazymatch goal with
  | |- acc_in _ _ => symexF_acc
  | _ =>
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | (keep_arith; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
           repeat (rewrite Z.mod_small by lia); lia)
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia
        | fwa_lia ]
  end.

(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runD_open = runD with symexF_open; runD_tail = runD's own tail *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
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
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac runD_tail := lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end.
Local Ltac runD_open s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac runD s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac prepD m s HRI :=
  open_fw; FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0;
  assert (MF : mapped m sp 200) by (intros x Hx; apply Hgr, HFRm, Hx);
  unfold mapped, dsl_SIZE in MS, MF;
  let SH := fresh "SH" in pose proof (SHW_SRI m s HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _); unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  clear RTC TB SSW SSP SSH SSZ;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let AMS := fresh "AMS" in
  pose proof HAM as (AMS & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS;
  (*             (   ): the four frame disjunctions as separate facts, so fwa_hide hides them during the runs *)
  let FA1 := fresh "FA" in let FA2 := fresh "FA" in let FA3 := fresh "FA" in let FA4 := fresh "FA" in
  pose proof frame_aparts as (FA1 & FA2 & FA3 & FA4).

Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

(** + 0x2d0 (back from the first fill_window; zlib 1.4): lookahead's shadow check, the spills S + 5932, shadow(S + 48),
    the saved wrap, S + 48 and &lookahead (slots 88 .. 112, 184); lookahead < 3 goes to the tail (+ 0x5bc), else the
    fields' addresses and their shadow addresses into the registers and the slots 8 .. 40, 120 .. 176, s10 = 2, on to
    the loop's head (+ 0x3c0). 1.3.1: the spills pv + 8 .. (slots 72 .. 96, 168), slots 0 .. 32, 104 .. 160 *)
Lemma first_checkA : forall regs m s (wv : Z),
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 2 = zw sp -> getr regs 8 = zw 2147450880 -> getr regs 9 = zw S -> getr regs 18 = zw (S + 180) ->
  getr regs 23 = zw (S + 5932) -> getr regs 25 = zw (S + 48) -> getr regs 26 = zw wv ->
  getr regs 27 = zw ((S + 48) / 2 ^ 3 + 2147450880) -> 0 <= wv < 2 ^ 64 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) m s6a_rom)
                 (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                          else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m' s6a_rom)
    /\ SRI m' s /\ sslots m' (TSL wv)
    /\ getr R 2 = zw sp /\ getr R 8 = zw 2147450880 /\ getr R 9 = zw S
    /\ getr R 24 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (ds_lookahead s)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ (3 <= ds_lookahead s -> SREGS S sp R /\ sslots m' LSL).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6aD ()) [] "#@]/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg003ng005NS1Cg005lS1Dp,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf2f1O9g007?!s<$f2O2g008Qg009iS1E!s<$O1g00;CS1F!s5&f3O3g00<`S1G!tr%=:S1Hf6g00>;S1IQ!u|$>^S1J!uj/Kg00?<S1Lg00?XS1MQ15Q1KO2dO3S1N!tJ$@;S1O!u#$O1O3Q!t/$Q1Hf7Q!s}$Q1J!u{$S1PQ1LQ!si&P!si&QO2Q1OQ!tD&!s%M1!s%O!uC&RO1S1S!s2%TO1!s$QS1U!s,%VO1S1W!u_/8!u_-1Q!y>%XO1S1Y!ug-Y!ug&Z!ug$p,!tW$!sk-9!sk-2Q!sf%[O1S1\!sk-\!sk$!sh$g00A?S1]p,1S!v]-1!s+'!{@$^O1S1_!u9,`O2S1aO1S1b!tJ/:!u71!s\$cO1S1d!tJ-d!tJ,Q!tE71!tN-2Q!sf%eO1S1f!vg3gO2S1hO1S1i!tT/;!tT1!t#+!x+&jO1S1kO1S1lO1S1m!ti-m!ti?!sY$nO1S1oO1S1pO2S1qO1S1r!tK/<!wE11Q!t>%sO1S1tO1S1u!t>-u!t>,f9!x51=!u;1s!u2%v!sc-v!t{0g00A\S1wQ1qg00B9S1xQ1K!se'!uq&yO2S1zO2S1{Q1VO2S1|O1S1}!~2$BVS1~g00C1S20g00CMS21f;O2S22g00CkS23f;Q!s~,;O1S24O2S25O!#3D$DGg00ENS26!}?71!s+1!s//1Q1l!xJ027!s,%8!xb1O1S29!t&:1Q!sT7:!tX=!s/$!t7%!s^5;g00FbS2<!#6JBHFWO<Q1~Q20Q2<!#4m$2Q20!s0$!vL-TO1S2=O2S2>O2S2?!vO$H8Q26Q29Q2:Q2;Q!t<R1!~\$2S2@Q20!zo&g00I>S2AO2S2BQ2>!w`&JF!t7\3Q21g00KLS2Cp,1pO1!uV$Q1]Q!s7'g00LTS2D!ub$!#90&O2S2EO2S2F!tU$S2G!tX$M1!ui`g00N8S2H!tX'S2I!t['!s:&Q!tD%J!us,O>!tAcPES2K!tA,L!tA'!s:&Q!uq&F!uq-MO2S2N!tS,QK!tScRTS2O!tS,P!tS'O!wK+SZS2QO2!tC,Tb!tCcUiS2R!sI$!tD%SQ23!tD$!s;'g00VnS2TQ1Cg00X@S2Ug00YYS2V!v+'!s_$WO2S2X!ti,[1!yA,!vX,!s,$g00\H!u/WS2YO4!u4&!~U0;O1S2ZO1S2[O1S2\O1S2]!zi1^!s[$!t`,!#?/62\!#3#+_O1S2`O1S2aO1S2bO2S2c!uP$]O!uP<Q!to23!sH/O2S2d!s@$F!tT1!t0%eO1S2fO2S2g!t5$^fS2h!t8B!x4'`<S2iQ!wX-S2j!sk$aWS2k!t}H!sn$bmS2l!sn1mO2Q23Q2m!#5B,:O1S2nO2S2oO2S2p!t9$dIS2q!t~E1]Q2jQ!s}%W!s_$eb!xe%!x`+3HUBO4Q1G!z2%foS2r!#=C$PO2S2sQ21O3g00gO!s_923!#6:'g00h\!sL>!|l+!sQ$il!tX>Q2r!sT+!tX&t!tX'k<!s_C!#3P&1KO2S2u!s_'lJ!s_CH!s_0v!s_'mX!uL:SfNQ!#J@HQfPO9Q1~g00nfS2w!}H/fR!t,0fQ!sP'okS2xg0112!t'3dsO4S2y!tH%fRO3Q1~Q1=g012ES2z!uI$A!sD&0O1g012^S2{Q1@O1S2|O3O1S2}Q!sP'fTf1O1Q!s?%!#L}$i201xpB1120!u9&RO1!#3u$13@S2~Q1>Q1>Q2~Q1B!s%$~g013ZS30Q26p,3RNGg014bS31p,2fxfVQ1IQ1<!~l1!#@P4!#?9-!s2%[!#3,%32!s,%3O!#?L5O1S34Q1LO3S35fUg015cS36O5Q!tN'1g0176S37!vG%7VS38Q1yg0183S39fTO1O2!tr:!tf21Q!tS=:!tS&;!sq4!uY;!sw%2!sw9!s{%<!s{&=n010!s#$20000f0Q36O5!#3^$!zGI0fT!yu&19PS3>!sP$f0g01:fS3?p,1SfSO2!yh&!#Gh&1!#Gh&K!tW&@!#MH%!#Po%S3A!sV9P!sV&BO2Q1WO3S3C!sO9Y!sO&D!#NI/S3E!sU9JQ1nO1S3F!s]&G!#I2&Q1wQ1aQ1zO2S3H!#Hh$3IO1S3JO3S3K!su<kO1S3L!su&MO2S3NQ1OQ!y/&1!v/;y!sX&OO2S3PQ1HfVQ3O!v_=J!#QB$3Q!s^&RO2S3S!s^&R!s^$20Q1yQ!zP,~g01<9S3T!xH+f2O3Q!x&'1g01=NS3U!vS,!uk$W!~#%O2!s$5i212m'pB0121O2i221R!s3$2O2f0Q!#4L1T!#4L0S!yU$Q2xQ!#4-'U!#4-&Q!#3Z-W!#3Z3!#3U/U!#3U$!sr3V!sr8X!srAV!#Gn$!#4B5Q!#4=,!~h+ZQ35fYQ!~|1Q!~w$Q!~r$Q39fX!sz$3;Q!}'hX!vT%!|~+Q!|y&W!y@'!|O%!|+%!{[%!zj/!zJ+X!zJ3!z2%Z!z24!yj%Z!yj4!uM&!y3>!y,'!y$/!wg-X!wg8[!wgAY!{0&!s]3\!s]AZO1!xDM^Q35f]!xDB\!xDp\!xD:[!xDR\!xD9^!xD:^!xD4\!xDW!wR2^!wRA]O1g01>a!#Jj/!#IP7!#;%+8O1S3XO1S3Y!#:r4Z!#KMGg01?jS3[!sS,Q2AO3Q1=Q1~Q20p,1Sg01@nS3\Q1<f0O2S3]!#Gn$3]Q2BO2O2f4f1f2f1f!v9$i232Hx!v#$3!s+$0Q3[f_!t&+S3^eQ3^!t1-2spQ!s{-1]!s9%!ut0!#Yj'S3_O2S3`!tG$5f1p,4HFRm!tL'!tF3`!t,&_O3S3aeQ3ag01AX!z?F!vA%p,4HSHWp,3HAMp,6HLFimgp,6HFRimgfaf`f^O?g01Bo!#7p/!sp&2spfaO6!#9]$DBS3bfbO1!s5%EYS3c!s5,G5S3dQ26fb!vJ'!|<$!s:&!#Wh'Q2E!s?2H!s?;!#UJ'M!s?2!#Ir&2Q!}H&CQ1CQ20!#S2+f1O2S3e!#LU$f2f1O2Q2XO2S3f!#K5$f2O2S3gg01HBS3hQ26fgf4f3O4!{D+!s++i244len'!{X$4i252P!s2%5!up%INS3i!up&2spQ2<!te$g01J^S3j!us23!#L^&WO2S3kQ3jfc!u/,Q2WO3!}_;!#5ELfQ35fe!#5EAd!#5Eod!#5E9c!#5EQd!#5E8f!#5E9f!#5E3d!#5EV3bfd!{0$Q3cfe!s0&!z-$e!{56e!{5;e!{5;e!{5;e!{5;3eQ3fQ3gQ!z\%j!z\;!zT%!zN+Q!zI%e!zI0Q3j!u&23Q!z9%f!z9K!v8%f!v8/f!v86f!v8;f!v8;f!v8;f!v8Jk!v8Qf!v84f!v88g!v8H!}IMjQ35fi!}IBh!}Iph!}I:g!}IRh!}I9j!}I:j!}I4h!}IXcfh!z,/i!z,6i!z,;i!z,;i!z,;i!z,Jn!z,Qi!z,4i!z,8j!z,I!t}+j!v+6j!v+;j!v+;j!v+;j!v+Jo!v+Qj!v+4j!v+8k!v+F!}1MnQ35fm!}1Bl!}1pl!}1:k!}1Rl!}19n!}1:n!}14l!}1X!xr$l!yy6m!yy;m!yy;m!yy;m!yyJr!yyQm!yy4m!yy8n!yyG!t{+n!un;n!un;n!un;n!unJs!unQn!un4n!un8o!unD!|gMrQ35fq!|gBp!|gpp!|g:o!|gRp!|g9r!|g:r!|g4p!|g]p!yc;q!yc;q!yc;q!ycJv!ycQq!yc4q!yc8r!ycE!ty+r!uS;r!uS;r!uSJw!uSQr!uS4r!uS8s!uSB!|6MvQ35fu!|6Bt!|6pt!|6:s!|6Rt!|69v!|6:v!|64t!|6]t!yH;u!yH;u!yHJz!yHQu!yH4u!yH8v!yHC!tw+v!u8;v!u8J{!u8Qv!u84v!u88w!u8@!{XMzQ35fy!{XBx!{Xpx!{X:w!{XRx!{X9z!{X:z!{X4x!{X]x!y,;y!y,J~!y,Qy!y,4y!y,8z!y,A!tu+z!tuIp+01@!txQz!tx4z!tx8{!tx>!z}M~Q35f}!z}B|!z}p|!z}:{!z}R|!z}9~!z}:~!z}4|!z}]|!xmMC!xmQ}!xm4}!xm8~!xm>g01L2!#mnEp,3HD2p,3PV2!#jX$O:Q1~Q2@Q!$8_%!$K82!#o@1eO!#o63lO2S3!$6x-1!$MG$3nO1S3oO2S3pO2S3q!t1&21!uU+O2S3r!s='FQ!sN%s!s7$I!s='J!s=&t!s7$L!s='N!s=&u!s7$P!u5+!$5U,!u:2RO1S3vO1S3w!u1'xO2S3y!sp&z!t%'X!s7$!sx,1]!#rN9!s%d2!vm4!s$KS3{O1Q1VO2Q3ZO2!x_$!$Ii,!uH%|O2S3}!y8%S3~!s,$4!yH$S41!s,%!{[%!xx$g01MKp!#p88O!#l~%N_S43!#SB&2S4!zp$43!zn02!s:'H!s:6!#8Q,!s:+!|f-!s:+!{P/!wQ,g01P0Q2<!ug,3|!}t/S45!#5_Kp+01EQ35p+01D!#5e@!~3$!#5hn!sw%!#5k7p+01B!#5nP!tm'!#5q4!uZ&!#5t6!sA&!#5w0!u_-!#5zP44Q45g01QC!#43G5HFRapO8!yk%R_S46Q20Q3m!{-,Q3`p,1S!xD%7!y,$!sJ%y!sJ0!yT+!sO%8!sO,2J!sO2H!sO/9!sL'N!sL2K!sL/:O2S4;O2S4<!zY&7Q4<!yyPJ!yy&I!yyEH!yysH!yy=G!yyUH!yy<J!yy=J!yy7H!yyX!wA$1~Q48Q4;!wJPN!wJ&M!wJEL!wJsL!wJ=K!wJUL!wJ<N!wJ=N!wJ7L!wJX!wA$1~Q49Q4:!wJPR!wJ&Q!wJEP!wJsP!wJ=O!wJUP!wJ<R!wJ=R!wJ7P!wJX9Q4:g01S9!$Q~7+01Qp+01MO!$N_&1E!s;$O!$X:,O3g01TO!sg;R!yL$!sg+!$YN%1UeS4=!sF$!u-$2E!sm$W?!sm;!w#&!$S''1XV!s=$!#FU%g01Z5!sb;T!v>%!tQ3[KS4>!sF$!tQ$!uG1\c!st;U!ux%!tX,^<!s=$O1g01_VS4?!$Yl13O1O2!s{$`3!s{;!uC$R!w,,F!s;$!sL/!sg$aI!sg;W!v+%!uZ3b_S4@!sF$!uZ%!st0d7!st;X!v5%!uZ,eP!s=$O1Q4?!$Zm1!uU,fm!sv;Y!v@%!|z$!$Yq%1hGS4A!sC$!xp%3Q!s5+Q2nO!#KO$ie!sy;Z!v@%!sy0k<S4B!sC$!sy%0Q!s5+g01lVS4C!sD+!t,$n2!t,;[!vS%!$\`%!|r&[O1!s]$oJ!s];\!vE%!$[?&!t>%\O!sg'\!{S'2g020`!sl;]!u~%!uR/226S4D!sC$!vM+!s5'Q2o!uF%23U!sy;^!uo%!sy04kS4!~-$^!sy+!s5'!sy,6D!sy;_!v1%!sy07ZS4!zz$_!sy+!s5'Q!$pd$Q!$`r9+01`!vA%!w:'!$`o$+01`O1!st%k!s`;a!v$%!tY,Q!$`d$+01aO1O1S4G!t\&G!uP&Q!$`I9+01b!uz%!$`K'!tU'bO1O!t#-b!td'T!}#$U!s=1!vZ$98!t2;c!v3%!vZ0:N!si&c!u%%H!u%&H!vX&g02;j!sw;d!vG%!sw0=BS4I!sC$!{u+!s5'Q1K!sy&>Z!$D{-p+01f!#Nv'+01eg02?gg02@B!sNA!#HO%2AM!#W`%f!sA,4!sA%BX!sA<Ca!sA<Dj!sA'!#Hn'!#=0%1S!vO&eO1O6g02F5!sl,2zp!sD-4!#;K'+01AO3O9g02G>S4J!t'+1ag02H@S4KQ!s%'g02H_S4L!wV%MO1S4NO1S4!#=T&eO1O5g02I>S4Pp!$f/'4QQ!$tp$2!$df%4R!zT'sO2S4S!#Zf-S4Tg02IoS4UQ1KQ2=O2S4V!$@K%1KO2S4W!sd'=!y$%21Q2>O2!sl1X!t?'!sY$Yg02JWS4Zg02K3S4[!t&%f1O3pB0000i262HapB0126S4\Q4YQ4Z!t6'!t'/!sF$]Q!tl%1yO2S4^Q!ta+1y!ta+1zO2S4_!td1`!t#&!tO%1y!tO,!tI'a!tI0!sk%b!tL1c!tL&2nO2S4d!tL,2n!v/,o!v/3e!tI02n!tI5f!ul1o!ul3g!tF&3oO2S4h!tF,3o!tF+3p!tF3i!tF03o!tF5j!tF0!sh0!sF$k!uf'4O2S4l!uf-4!uf,5!tF3m!uf14!tF5n!uf15!tF3oQ4P!$l#14pQ2LQ4Y!sZ'uO2S4q!tG1r!s]$!$k}/4sQ2I!s]-vO2S4t!s]1ug02KWS4vQ1q!xf&w!xt'qO2Q4b!s4'{!ua3x!t@$!#`&'!|q$yQ2PQ!|w,tO2S4z!s]1{p-0Q1Cg02LHS4|g02LhS4}O1g02MTS4~Q!s3&N4S50Q1Cf1O2S5!s8$RS52Q1C!sE$O0S53g02OTS54!s;'P?S55g02P^S56Q56g02Q>S57g02Q^S58Q!sQ&Q55Q!sG$Q!sB$RBS59!sB;fS5:!u#%SQS5;Q1CQ3ZO2g02T4S5<g02T[S5=Q1CQ13O2S5>O4g02U>S5?O7g02U^S5@!t+7f3O6S5AO7S5BQ2{Q56O1Q!tW9Q!tR$Q!tM%2!v0$CQ5<Q5>O4Q5?O7S5DO8g02VB!se,7O2S5Eg02Vdf0f2g02WVS5FQ37g02X0S5GO2S5HQ1G!s9&Pf0f2O2Q5GO3dg02Y<!t=%f1O3O4S5Ii274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!{b$:i2;4__p!s4%;!xu%!#;p%3Zf0O2!xX%J!yT%!s3%K!|'-:!s+$;f0Q2?!#P-$+01hO3i2<7__arith!tE$<i2=8__sat193!s8$=i2>!s8'4!s8$>i2?!s8'5!s8$?i2@!s8'6!s8$@i2A!s8'7!s8$Ai2B!s8'8!s8$Bi2C!s8'9!s8$Ci2D!s8%200!s8$Di2E!s8'1!s8$Ei2F!s8'2!s8$Fi2G!s8'!u&%Gi2H!s8'!u&%Hi2I!s8'!u&%Ii2J!s8'!u&%Ji2K!s8'!u&%K!vm%!#^S%S5LQ4QQ4TQ4VQ4XQ4\Q4]Q4^Q4`Q4aQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ4rQ4sQ4uQ4wQ4xQ4yQ4{Q1CQ4|!}v$Q!}~&Q51Q!}j&Q53!{@9!{W>g02Y[S5M!{b$>!{e&!#o15XO1S5N!#jg%5O!s,%PO2O3Q!}X$Z>S5Q!|O,1KO2S5RQ10Q3nO1O3S5S!|V+T!}AJ!tc13_O2S5UO3S5V!}O$!t=%RQ1<O3S5W!t,&O8Q5EQ5I!wa$!wg%!y_%9!|2%!|~$0Q1]f0Q5PO2!#lf$5X!s;&1!t6&Y!#9/2:f!#m>$!$_I$bO2S5Z!s~$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!u-%J!s+$!yo$3`!tX$g02ZaS5[Q4:fG!s5$\5S5\Q4:O1Q5[Q49fIO2Q5\Q49!s8&8fN!s8&8!s8&7fS!s8&7!s8&6!~}$@!t7$mQ1VO2!#mQ+!#qvR1!s%Q2!%E-'!s$[!#ic$Q3qO2O2S5]fY!uT%5]!uT+!#?+%!#p%&O2!#V7&WQ21O3O2S5^p,4HINP!sb&^O1g02]K!#\a+n!#Rm$2]mS5_Q!#\{-n!#Od&!s5+!#DX$!#`$-!sJ$O3!s:0o!s^$37Q!sv120!sv020!sv'!#akM26!#ak$25!#ak7f3!#a[m24!#a[;23!#a[S24!xD$!#a[526!#a[;26!#a[5!sp$!#a[Q1!sg01!xa&^Q!w#%!#qXG2HFO9S5`!#O6$_kS5a!we&2fQ4?!|_O!%GJ1n!{pC!s$%S5bQ2fO2O3S5cQ1~Q!tO'g02`mS5dQ2fO1S5eQ4?Q5dQ5bO1Q5e!sW%f!sW/Q4!#>>$Q3Z!#{t$3S5g!sG/p,1SQ3lO3S5h!s_0!$&d/S5i!sC1H!sC0j!sC1!#{-,3S5k!sC1!#G+&3xO3S5l!y^$k!sF-!$'m5S5m!wQ%b?S5n!u-4o!t/$n!u-9p!sC1!u-1q!sC1!u-1r!sC1!u-1s!u-'n!u-@t!ur01]Q1w!#S}$zO2S5u!%,@$5vQ1]!yn$wQ4?Q3m!#c,+S5w!sR&xQ5uO2!s@/yO3S5z!t/5!ux,!s`%!%P8$!t102F!so/|!sO&}Q5{!t1/O3S5~!t-7H!t-/60!t-6J!t--6!sO'2Q60!t-263!t-7K!t-04!t-6N!t-/5!sO&6Q64!t-37!t'4O!t'08!t'53y!t'/9!sO&:Q68!t'3;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6N!v:$cQ6M!#9-O8!#9-%7Q36O5S6O!#91-;!#8p%S6P!#8sS6!#8s<5!#8sT6O1!#8s98!#8s<8!#8s66!#8sAS6Q!#sS7!vy%1~Q5fQ6L!w&P<!w&&;!vk&RQ!vnV:!vn=9!vnU:!vn<<!vn=<!vn7:!vnDS!vn9!ve$1~Q5gQ6K!vnP@!vn&?!vn&T!vnW>!vn==!vnU>!vn<@!vn=@!vn7>!vnDU!vn9!ve$1~Q5hQ6J!vnPD!vn&C!vn&V!vnWB!vn=A!vnUB!vn<D!vn=D!vn7B!vnDW!vn9!ve$1~Q5iQ6I!vnPH!vn&G!vn&X!vnWF!vn=E!vnUF!vn<H!vn=H!vn7F!vnDY!vn9!ve$1~Q5jQ6H!vnPL!vn&K!vn&Z!vnWJ!vn=I!vnUJ!vn<L!vn=L!vn7J!vnD[!vn9!ve$1~Q5kQ6G!vnPP!vn&O!vn&\!vnWN!vn=M!vnUN!vn<P!vn=P!vn7N!vnD]!vn9!ve$1~Q5lQ6F!vnPT!vn&S!vn&^!vnWR!vn=Q!vnUR!vn<T!vn=T!vn7R!vnD_!vn9!ve$1~Q5mQ6E!vnPX!vn&W!vn&`!vnWV!vn=U!vnUV!vn<X!vn=X!vn7V!vnDa!vn9!ve$1~Q5oQ6D!vnP\!vn&[!vn&b!vnWZ!vn=Y!vnUZ!vn<\!vn=\!vn7Z!vnDc!vn9!ve$1~Q5pQ6C!vnP`!vn&_!vn&d!vnW^!vn=]!vnU^!vn<`!vn=`!vn7^!vnDe!vn9!ve$1~Q5qQ6B!vnPd!vn&c!vn&f!vnWb!vn=a!vnUb!vn<d!vn=d!vn7b!vnDg!vn9!ve$1~Q5rQ6A!vnPh!vn&g!vn&h!vnWf!vn=e!vnUf!vn<h!vn=h!vn7f!vnDi!vn9!ve$1~Q5sQ6@!vnPl!vn&k!vn&j!vnWj!vn=i!vnUj!vn<l!vn=l!vn7j!vnDk!vn9!ve$1~Q5tQ6?!vnO30!vn&o!vn&l!vnWn!vn=m!vnUn!vn;30!vn<30!vn7n!vnDm!vn9!ve$1~Q5zQ6>!vnP4!vn%33!vn&n!vnV32!vn<31!vnT!%s1%!vn74!vn=4!vn6!sp$!vnAo!vn9!ve$1~Q5~Q6=!vnP!#dB%3!#dB&p!vnW!#d-<3!#d-T3!#d-;3!#d-<3!#d-63!#d-Dq!vn9!ve$1~Q63Q6!$eoO3!#d-%3!#d-&r!vnW!#d-<3!#d-T3!#d-;3!#d-<3!#d-63!#d-Ds!vn8!ve%1~Q67Q6!$e;O3!#d-%3!#d-&t!vnW!#d-<3!#d-T3!#d-;3!#d-<3!#d-63!#d-Du!vn97Q6;g02cZS6vg02d;S6wg02eCS6xQ26!t?$g02fIS6yp+03Ag02gMS6z!$4}$gjS6{Q1Cp,1SQ!s0&2sp!s1%!#u|+!s5&H!s51K!s51O!s51!#x;'!s6%!$QZ+!s6&F!s60!u{$!sA&!v1%?O1Q4|Q1CO1O3!s$7g02hJS6|!s0$iQS6}Q4=!s`+@!s0+>!s0'!$T>&3?!w~$4g02jVS6~O4S70O3S71g02kZS72g02lbS73g02mjS74g02o2S75Q!$Oo,!s%mOO1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7!tP$PO1S7QO1S7Rg030:S7SQ1`O1O2S7T!$OM$7UQ1V!u&$LO1Q7SQ2!vg$S7VQ6{Q6wg031BS7Wg032JS7Xg032j!sN'!sV/Y!sV+3\S7Zg034dS7[Q7RQ1`!$+k&fO1O1S7\O3S7]Q7[Q!wG%!tr%^O1S7_Q1P!$,A,oO1S7`!s\%aO3S7bO2S7c!t:%Q72!t,&4OQ!x9A!t'%dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO4S7n!t8'WQ!ur$5jS7oQ7mQ7SQ1yO1S7pO4S7qQ4|Q6wO1O3S7rO3S7sO3S7tO3S7ug036\!}p'!}M$3lQ1ap+02CQ4v!#}317vQ2P!$M,+68O!$M,07wQ4vQ!#~=&7x!sN'5!$Mc-66!s\3y!t8$!$%Z/7zQ3r!sZ,5!$N?27{!t8$!sT'|!t&'1!t802!s\3}Q4vQ!$&=&7!$`8&5|!s\/5}!s\280!$DR0!$Dp4vQ!$#|&81!tJ'9!tX0:!sz32Q4vp!$,O'83Q2@!tQ-u!sU34!$Eq<vQ!$,i&85!sf'w!uG0x!st36!$FO6v!$'m187Q2L!u9-4!sl38!$G'0v!$,]189Q2I!sf-0!sf3:!$G_$!$Lz%!$GbU!$R07Q5DQ5AO7S8;!$FJ+D!$EQB!s+$;S8<!$NX/21f0O2S8=f1O2S8>Q!$NQ6S8?f0Q!$C+$2>O2S8@!#={&JO!$L=$!$E^}i2L!$La&!uG%Li2M!s8'!$NS$Mi2N!s8&1!$NS$Ni2O!s8'!$NS$Oi2P!s8'!$NS$Pi2Q!s8'!u<%Qi2R!s8'!$NS$Ri2S!s8'!$NS$Si2T!s8'!$NS$Ti2U!s8'!w?%U!xZ3g0381S8A!x:&!xd'!$KG?Cg038OS8B!$KI&lO2S8C!$K0%!x[;!$^q&lO2f!v%%<Q7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q7~Q80!$bT&!#8C'SO1S8DO1S8EO1S8FO2!$^[+!s4$!$bi%xQ1K!s7$S8G!{_1!$^c/8F!$^c2!$^`/!sb0!sC$!#47?81Q82Q83Q!#36=85Q!~^887Q!~0289Q!}Z-!}]tA!s@<!$Q0G8CO3S8HQ5<Q!$Qv'Q!$\Y94O6O7O7!$R:H!sz&!$Qy'0Q8EO1O3!$Q{I!#3P$i2V4__p!#Gc$V!v],1~f1!#3c%1]f0!zu&IQ3pO2f2O2!$p3$!$RK$lO2!xo3!#3y%!s+$Vf0Q42Q2!#3t&2MO!}L%!#3t}!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$Ui2W!~f'!vO%Wi2X!s8'!#4X$X!}CC!{d~!{d>!{^C!{,W>!y{$!$Zz1`O2S8JO3S8K!$Z0&8L!zlBKQ8BQ8H!z\'7!$YYD!z=$f!z?&!tB%MO2S8NQ23Q8MQ8IO!#Ao$!$YP%1SO!#8s$!yo~!yo_O:Q2~Q4~!&W=$8OQ8O!#Rg&?Q8OO1S8Pg0396S8Q!#Fi%AQ!&qX%3:6S8RQ!#Qd$BQ6zQ1CQ!#QZ~!#QZP?!#QZ/@!#QZBQ6|O3Q!#QP'@!#QP'@!#QP'@!#QP-@!#QP$Q6~O4S8SQ7UO2!$\X$1!#N5&O4g03;:S8TQ8O!#AD$UO!&uk$Cg03;\S8Vf0O1Q8RQ8S!#N3'2O3O2i2Y2bs!z7$YO2eQ!#Uz+Q70Q7VO4eS8WQ6vQ6wQ71Q7YQ7tQ5FQ!$lU%!t4%Q8R!sU$!t$'S8XQ8XO3!sv4Y!sv$Y!sv-cQ7s!$fp~CQ!~x5g03<YS8ZQ1CQ!$qy$2O2S8[f1Q!#@p%O4S8\!#;|Ag03=7S8]!#3`T!#:]%!$qI$!''t%2S8^!#;i'!#<LD8^Q5UO3!$pq/O7S8_!#</'!tgW!#5C17\O2S8`O3S8a!#5b+8^!#5b&PO2S8b!#<e'!u-K!t&%aO2S8c!u9%!#6J,d!#=UDi2Z4__x!#=O$Z!xQ'6Q20Q8I!&DL$0Q5Y!&HS$S8e!sB&1]f1!uI&fQ1]f2!u7&g!#=g'2!td&h!sR%!#6v$iO2S8j!#=y5Z!$iI'1Sp+01TO3S8k!tw$!$iK~!uC'p,1S!uE&l!&Kn+!uH$m!uH'!s;%!uK%nQ1!s-$oO2S8peQ8p!v7,!}v'RO2S8q!s|&r!s?-_O2S8s!t,$!t&'Q8s!t$$!s1$q!vK$O2S8t!#3L5cO4e!~Q-nQ7rg03=[S8u!sN+1aQ!%/X&3?!%:i&3?!%3~$Jg03>iS8vQ!#aC/1C!#4,%!#6z'f0O3i2[1z!y2$[S8w!#@=~!#@=|!#?~@g03?GS8x!~Y,!#?8EGQ1Cf0f0O3!#>u&!vU&YO1!#>{~!#>{dS8yQ2r!xf/xQ1KQ2DQ1Pg03?nS8z!#db$8{O2S8|O2S8}O2S8~g03@NS90!sc-8}g03A1S9!#I[&2!z'-O2S9!$mY+!sV&O2S93O2S94Q1~Q!sF3!t[-Q3QO2S95O2S96O2S97O2S98g03A\S99Q92Q93!s+$7g03BE!s1$2Q5Fp-0Q92O2O3g03BkS9!wy%CQ23!w|$!x5$0!s4%!#=k$CPS9;Q23!&Vj%1i2\1y!sM$\!sS%S9<!|\7!#=Q%!ug-Q8}Q96g03CnS9!#:1$!s%2x!tR/!s1:x!sS&!t,$g03DTS9>!t|+E7S9?Q1x!t|&4O2i2]1m!sc$]i2^1n!s1$^Q1KQ1K!tr&1KO2Q8|Q95Q!tf82D!tfE!sJ$!tf+Q!ta'Q9?Q2D!t\,!tW%!tR'PQ1P!tR'PO2S9@Q8{Q3Qg03E[S9Ag03F@S9B!tY,8zQ8z!tQ:9B!sr&8zf0O!#qc&0S9CQ4OQ3Q!wX'QO2O<OBOBO<O6S9D!#4g~!#4g-UQ1KQ!zr%E!#Xv+95!#Xv'9!#g329F!#Xn/95!%8S39G!#Xq/!sh0!sF$H!#X+X!#TS,!s%:6{Q4}g03F_S9Ig03GKS9J!zC%H4S9KQ1CQ7;O2S9LQ!s?$Q!s:&9O2S9M!s:18O2S9NQ!sg+]S9O!s1%IFS9P!tA$KO2S9Q!sX'!~O$RO3!s6&4LO2S9SO3S9T!#tQ&3IoS9UO2!#8N&O3!#8P'!#Eh$!s+/!#Et$!wc$Vf3!#Et,9Wf9!sP'!s;%!s66!sd%!uP$XO4S9YO4O4f1!t066O2S9Z!si<!v#$[O4S9\O4f2!sa0!ui$]f4!tk,O4O4!%/{^!#E]&!~S$8DO2S9^Q5>!%/R%3J[S9_!sG$R!#Gj&XO2S9`O3S9a!#Dw&9b!#\9+!tQ:D!sHD!#V4VC!#IR,1Q3v!#9K$c!#GJG9cQ5<Q9^!#IG+9d!ts[!#_M8;O6S9e!tTB`!u9$!%<y$bO2S9f!vt+g!#`1-!vTz^O2!t>+h!u?;<O6S9i!t\|8B!t\'!{b$j!t_+k!t_;=O6S9l!v=~!v='RO2S9m!t_+n!t_;>O6S9o!t_F!tH@R!tH-7!w_-p!s}m!'M@%2S9q!t,+r!t,,!#sI<!#`LA8B!#gI/1:!#gI-7S9sO8!s$3!#g^EZi2_4__x!&r7$_i2`4__x4!s4$`i2a4__x5!s4$ai2b4__x6!s4$bi2c4__x7!s4$ci2d4__x8!s4$di2e4__x!t6%e!s+$;!s+$Vi2f4__p!t<%fi2g4__p!t<%g!#;[J!#R<$8f0O2!'GZ$!#9H$tO2Q5K!#vF+9O2S9uQ20f9f:O2O2S9vQ1~f<Q20f8!~i&w!%:@'21f:O2S9xf>!s:&3!sl+yf@!s:%9ufB!#P@%K!sA%zQ9z!s@%Q23f9!%^h%!#?G-!s+P!#T<'!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!#kg-!s+$f!s+$gf0Q8@Q2GQ20Q3y!#xw$9{Q2^!%e8$3[O1!%fi$!s0$!$&U+!#aZ'!#bX&p,1S!%-t,!#bP&!#HC$[!#R1$op+020p+021p+03Fp+03Hp+03Kp+03L!&4_+D2O!#Mr$!#N\~!#N\]!s+$W!s+$XO4O3O6O8Q2~Q!#fc-8PQ!#fV2!#bk&RO2!#V:$1Q4OO4Q!#cA+Q!#c<0m!#c7$!{`$YO2S9|!#Vf3nO4S9}!#Vi-!$0#'f}Q20!#Wt&pO2S9~!s4'mO2S:0!#W]5qO4eg03K>S:1!sw%O2S:2O6!s$'g03K_S:3!s\/!$1f%VQ7uO3O4S:4eQ:4g03LfS:5Q6w!t4,AQ8SO3S:6!s['q!s/'!$2U'!$3p'Y!t#,!$2I'O3S:7!#E,$S:8f0O4Q!tZ+AQ8SQ:8O4S:9eQ:9g03N4S::!$>z%!$>w$CQ3@O2S:;!'=7-!$?G+!sK+BO2S:<!'=+$:=!sG6DO2S:>!'<|-:?!sM5!':v%\!':n$:!tI$AQ1bO3S:B!sU<d!sU&CO2S:DQ1iO3S:E!sU<m!sU&FO2S:GQ1rO3S:H!sU<u!sU&IO2S:JQ1Op!#k:%3S:K!s\<v!s\&LO2S:MQ1}O3S:NQ4ZO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2p+03<Q::Q:=Q:Tp+03;!s4$?Q:Sp+03:!s4$BQ:Rp+039!s4$EQ:Qp+038!s4$HQ:Pp+037!s4$KQ:!u$$6!s4$NQ4Zp+035Q1L!#HU$!s$,!uB,!x]$Q!#p`'C!#p`~!#p`W@Q!#p`-A!#p`QA!#p`'A!#p`'A!#p`-A!#p`-:UQ7_O2!{_1:<!v@&:UQ7SQ1VO1S:V!sL4>!sL-R!sD4A!sD-T!sD4D!sD-4Q7R!t6$gO1O2S:W!sT4G!sT7!&D|$:X!sT4J!sT-5Q7kO1S:Y!sL4M!sz13Q:X!%L]$:VO2S:Z!sW&4Z!$JX3:[eQ:[eg03NOQ:U!y[&{g03OWS:\!#S$$P7S:]O2S:^g03Q?S:_Q1CQ:]Q1KQ7_O4Q6{Q:^Q!s=,PQ:V!s=6YQ7R!s=6\Q7T!s=6dQ:W!s=6mQ:X!s=6uQ:Y!s=6vQ:ZO4Q4|Q:^!z35S:`O3S:aeS:bQ:aQ:!&Jm&2!&DU%>O2S:cO2S:d!w5$~Q5L!sC$2sp!sD&eO2S:f!sD&3rQ2!&D~-!sH$gO2S:h!sH&2I!sH$H!sH0iO2S:j!sH'L!sH$K!sH0kO2S:l!sH'P!sH$O!sH0mO2S:n!sH'S!sH$!%G9+!sI$oO2S:p!sI'0Q2!&0c-2S:qQ2!&,F/JQ11Q2!$GY$:rO2S:sO2S:t!sh1F!sh-u!sh$F!sh2!%|@$:vO2S:wO2S:x!sh/!}~%2S:yQ23!s3$Q25O2S:zO2S:{!t;0!#3M$B!t;%|!#f;+BO1Q!t-%}O2S:~!#7e$;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;7O2S;8O2S;9Q::Q2@Q:c!#m~~!#m~]8<Q8?f0Q!$@?+M!$@?~!$@?$!s+$!#D}Y!vfC!#~b:!vr$!$;c~Q!$;`r!#~`E!#Qt-TO1O3S;:!#Qw+;;!%fHI>Q8BQ!s`+S;<!$;#H!$:n-20Q8I!'m]%S;=Q23f!#3$%;>!$:[4f0!$:R+!z/~!z/hO4S;?Q::Q:fQ;8Q::Q5LQ:ep+01L!zK~!zK^!zHZ!%lf+!xoE!yM$XQ!xJ1Q!%k9~!%k9$!s+$!x7^@!x7$hQ;7Q::Q3rQ:g!#7?~!#7?\!#3Ws!#cVE!#~k+A!#aL-D!~lR!#[-%!%zn%Q!%za:!%`c+p+03L!~c~!~cfS;A!#9o~!#9o_!s%2Q1!#uTAQ9I!#tu0:O2S;B!s:'!#u:'!#u/%Q9R!sU16O2S;CQ9S!#My,!#t_0S;D!#tb=!#tX$!#sN19]O4S;EO4!#sj'9Zf9Q!#tA7!s\-!#su$!#so$4O2S;FO4S;GO4S;H!#si`!$9x$yO2S;I!#q'/S;J!#iQ`M!uT$cQ9^!$:;$!#t['9jO3S;!$:I';L!#mA~Q1CQ3wO2S;M!#t%G;M!tz$c!#?E,N!tnZ9e!s@<i!s@<l!$V%`;K!$@[%!&$v';OQ9oO7!s$%!#qK~!y_$2!+BQ$;PO2S;Q!tR+R!#qS:?O6S;S!tg\!#rT<@O6S;TO7S;U!t&C!#qzD!#q=,;<O8S;VO8S;W!#p<&S;X!#pCJ!s+$_!s+$`!s+$!&C\$b!s+$c!s+$d!s+$!#oc/!s+$f!s+$gi2h4__p!#pi$hi2i4__p!#pi$i!#5|P20Q1yf8O2S;Y!#p&'9O2S;ZQ9tO2S;[!#PL'!sM%\Q20!sJ%O2S;]!#o{$1~f=Q1~f>!sS&1]f3!#pm%7O2O!&-Y%;^f?!#Y0&Q!#ow$A!s0%;\fC!#p%'!t5$_Q;_Q23f8!&F[,S;`!#oj@S;a!#oy|!s+$h!s+$i!#p,$9{Q41Q3rQ3qQ2@!#SQ%\O1!#p2%\!#p2'\!#p27!#p%9!#>i,1[!#p$'2p+02Np+03Ip+03M!#o{/!#>F$!#Eb~!#Eb_Q::Q:jQ;6Q::Q2IQ:i!$Dx~!$Dx|!#}s\!#EE'!#E@LS;b!}W'Kf0!#E33S;cf0!yT+!x|%O!$o1$!#E-~!#E-_d!#E-~!#E-n!#69G!#D#B9Q!#Cj23!#Cj+!#C>$e!yrC!#B^D!#ApD!#@J~!#@JM9o!s@;;S!s@<OQ;T!#@F&!#@J]!#?b<AO6S;f!$5Q~!$3e'!tQ;BO6S;!$8Z~!$8Z&j!$3y'!tY;CO6S;h!tY-;V!#@l&i!s,%j!#@s~!#@s0!#@k$!#@c$i2j4__p!$2N$ji2k4__p!$2N$ki2l4__p!tL%l!~'[YQ;[Q!#@]6f?Q1~f@Q1~Q;^fA!#r\-!#@R%C!$1i-8O2fE!#@c'GO2Q!#@CDk!#@C~!#@C+!s+$j!s+$k!s+$l!$1\'9{Q40Q2IQ3s!#@^\!$1j1!#@^'H!#@^EL!#@c&HD2O!#9c$!#@]~!#@]dlQ;5Q::Q2LQ:k!#@]~!#@]];bQ!#>d$K!#>d'HD!#>d~!#>de!#>a~!#>aw!#3e>!#\r2!#\L'O!s+$QQ;CO3!#\L%Q!$R#F!#[T%6!#?:-!$P:,!#\'19Vf6!sE,f2Q;F!$P^G!#9_9!#9&88O6S;l!s[R9O6S;m!s[R:O6!#@9~!#@9F!#YwH9a!#Yw1Q;S!#@T-!#Y|{!&^1'!$Iz$;nQ5<Q9`!tT+T!#=q-i!#=ag!#=OA!#=G$!#=?$!#=7$i2m5__p1!$]v$mi2n!s5$!&fh$ni2o!s5$!$@&$o!}-Z1~f6Q1~f7Q1~f8Q1~f9Q1~f:Q1~f;!#=y&!#WN%!$c_$K!#e%$o!#WQ%f=O!$1`1!sW'!v{%f5O2f?!$I5-7O2!#Ws&!#>G$6O2!#>X'0!s7'E!#X3'6O2Q23f6!&xg3!s+>!#>VH!#>DS!s+$m!s+$n!s+$o!#>V-2gQ3~Q2LQ3t!#>_2!#>A+F!$I,H!#>2'F!#>74PV2O!#9B$!#vR~!#vRapQ::Q:nQ;4Q::Q2PQ:m!$-k~!$-ke9{!'&c++03I!$-p~!$-p~!$-p~!$-p~!$-pV!&mE2xO2S;qO3S;rQ5<!$-<+!#7t-!$-FX!%B3$!t-$s!$-P%Q!$-C:P!y_~!y_tO4S;t!}c$pQ;3!}c$SQ:op+02b!#E9~!#E9~!#;:A!#EK9!#{4AS!#zv9!#zsB9]O4!#zS%!#EL'9\!$o6'9Z!$o+S!#C`~!#C`D!#\s=T!s@<f!s@<g!s@<h!~t<!#Ft8D!#Ft<!#3KI!#[D$kO2S;u!#Eo2!tC:E!%Oh$!s$5!#F5C!taF!t^%sO2S;v!#}4&vO2S;w!tl%;u!#jL3!#^Pr;w!uwBFO6!ucc!t7%v!uBa!$qk<G!tpH!s|:!$q0;H!s|_!#|w;I!s|0!#{{+!$m?L!s+$!#b,k!s+$!#K\/!s+$!%/k$!%/f$oi2p5__p1!$mD$pi2q!s5$!$mE$qi2r!s5$!#|q$r!#7ck!#Kq8!#bl6fAQ1~fB!#L7,f6!#L+&C!#L+2!#L2%20Q;Zf7!#c@%xfFO2Q9x!#cM%I!s=&yfK!#ca'MO2Q!$m|$!$mv$>!$mt~!$mtL!s+$!#L>M!s+$p!s+$q!s+$r!#LP/pQ3}Q3zQ2PQ3u!#LY9mQ2jQ2W!$UL,!$n_@!$UR'!#Lb'Cp+03Dp+03E!#Ll7!#`+%!#@a$!#B5~!#B5axQ::Q:tQ;2!s/$qQ:s!$DF~!$DF~!$DFn!%'i$]O2!#~/0!$DNb0Q2]!$DNC!'cA,p+03G!#OK~!#OK~!#OK$!yD~!yD~!yD4!#OKB>Q5<Q!%2,'!y</!s]B!%q{':r!#wx'!#OdVf0Q2b!#8f$3f1!st$!yu9^!yu~!yuuO4S;yQ::Q:xQ;1!s/$uQ:w!#4R~!#4R~!#4Rm!#g6$!#4Jn!#d=&!#4OBg!'cB/3F!#4O~!#4O~!#4O~!#4O~!#4O\!#:v%f!#3p+!#4WVv!%:L+;z!#4ZZf!#4Z,vO2S;{!z'9d!z'~!z'uO4S;|Q::Q:{Q;0!s/$yQ:z!#g}~!#g}e!$s0$[!'P%$+03[p+03O!~5~!~5~!~5~!~5~!~5^8BQ!'U{'S;}!#TI-}!}SV3f0!'x9'3f!'h63!}P-!$ye&[!yK~!yKrO4S;~!}L$~Q4Z!s/$|Q:}p+01W!yg~!yga!#VlK!$,y4L!#g]6T!#gIL9Wf:!s1']!s1+!$-7&:!$b^%:O2!#g<$!$-02Z!sY69X!sP$!#h%'[!#h%R!%V~D!%U1\!#BND!$]Y'Q!%S&]9lQ!%UF]9hQ!%Q4G!#ad;!$_EF!$^crzO!%OyW!s+$!#a`Gi2s5__x!$,`%!&&W$!#ao<!|dP!#_x$9f0O2Q9tO2Q9v!#GX18O2f!+IM$f>Q!%O0'2!%Nj'yfB!#_l'D!#_l0:v!#_l~!#_l9s!#7l$!s+$!#_r5!#_6/^Q2g!$CzA!%3i+!%NpP\!#_7$!$D1'!$+x$Gp!#_7=!$,'~!$,'e!%DN5O!%DT+!$2[%g03Q_S<0!%DV%D!%DV~!%DVWAQ!%DV-BO!%DVP!sV$@!s0+>!s0'!%DV'B!%DV-<1Q7QO2S<!#?X$Q<!,x=&!vP/Q<0Q<1Q7^O2S<3!sO&3!sO>dO2S<!+&M%<4!sO>eO2S<!%qI%<5!sO>fO2S<!$7N$Q<6!sO>gO2S<7!sO&7!sO>hO2S<8!sO&8!sO>iO2S<9!sO&9!#[o$!sO8jO2S<:!sO&:!#Ng$!sO8kO2S<;!sO&;!#Cv&!sO6lO2S<<!sO&<!sx'!%F94!s$%S<=eQ<=eg03RcQ<!yh$:\Q9BQ1CO2S<>Q:_!s4%Q7QQ2>!%DQ$!s=0^!s=9d!s=9e!s=9f!s=9g!s=9h!s=9iQ:rO4S<?!s@4jQ:vO4S<@!s@4kQ25!sq6l!sW&AQ4|Q<>O1S<B!|Y9S<!vG$DeQ<DQ::!}V$!wY'!|o+D!|o+D!|o+D!|o/DO1O1S<EQ4Lf0O6S<!&Sb%<FQ1JQ2[O1S<GO!&E~&0S<!%Tu$!t:O<E!&@s&!t0%I!t0&I!#U0%!t$'J!t$XM!s{%K!s{&K!s{2L!s{XN!s{%M!s{&MQ!uz1!%Vd%<OO2S<PO2!%N+$SlS<Q!t',f0!%^g%!#lA-1g03UDS<R!sN1S<S!t9&S!t90eQ<HeQ::Q<JQ<P!t5%VVS<T!u0,!t5<WnS<U!sN1S<V!t5&V!vE0eQ<J!t5%LQ<OQ1CQ<T!v0,!t09Q<U!sI1S<W!t'&W!t'3L!t'%NQ4Z!t'$QQ<E!s|;R!sB&S<X!su&X!v13Ne!#<&,!xN2g03Y@S<Y!#;w%F!#;w~!#;wW!tZ&!#;w%D!#;wQ!zs=!#;k'Z!~%%3S<[!v_&[!v_0!{w3<YQ<Z!}X-3S<\!s_&\!x70!s_:M!sZ%!,eF%<]!sZGN!sZ%^!sZ&^!to1!#9&+S<_eQ<_eg03ZE!xA&E!xA~!xAYB!xA0C!xARC!xA+C!xA+C!#7I-C!#A:,Q!#8~14LQ<G!s=6!&wr%2f!sB6M!s=9N!sp%!#9e,2S<`eS<aQ<`Q::g03[NS<b!%iS%EQ<ZQ:_g03\VS<cQ37Q7[Q!&yA$!%V=$!-Nl%<dO3S<eQ7XO4S<fO4S<gQ1~Q!sp3Q!sk&b!sP&hO4S<i!sP?]!sP&jO4S<k!sP?[Q7_!&h',_O1S<lO1S<mO1S<nQ1JQ7`O1S<oO3S<pQ5GO4S<qO4S<r!s~D<o!t%-!,=4$1S<sO3S<t!sp&uO4S<v!spEs!'{k$<w!s^&xO4S<y!s^D3x!tP&8E!tK%zO3S<{!sk&|O4S<}!skD7\Q7aO3S<~!s^%=0O4S=1!vuJ<m!tH$=2Q7\O3S=3!sk&4O4S=5!wbN2Q11Q;PO1S=6O1S=!-K'%S=8Q=2O3S=9!t$&:O4S=;!t$Q2!t$&<O1S==!t$'>Q=8O3S=?!t$&@O4S=A!t$G5OO1S=BQ=>O3S=C!sf&DO4S=E!thQ!-5L%O1S=FQ=BO3S=G!su&HO4S=I!suM!,wd&S=JQ=FO3S=K!sp&LO4S=M!spD2!{w$==O1S=NO3S=O!sf&PO4S=Q!tXG2ZO1S=RQ=JO3S=S!sf&TO4S=U!{5EFQ2nO3S=V!s^&WO4S=X!|MEzQ=RO3S=Y!s^&ZO4S=[!vXH9O1S=\Q3!vN$]!sf&^O4S=_!sfEPQ=!{[$`!s^&aO4S=b!s^D=NQ1pO3S=c!s^&dO4S=e!#E3$=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=nO2S=oO2S=pO2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2Q::!#=$%3IO!&Uc&3HQ<dO2!%fD$=y!#i\N!$RY-!$RMjv!-8$&!tx&1aO2S=z!'$y+3HO!#^N/!#j7CQ1!#`<0!#q22!$Qi4;Ff5!&C8,={!s5/!#i:+!#i%%2Q9W!#hfF!s=;!%&pE!%LG$mQ8!|g$|!$JCJ!t$F!%cn-!-^6&O3S=}!t24DO8O8!#h`\!$Ib97O6S=~!#h{_l!$KI^;m!sdE!&:q-!wsK!&s}+VO2S>0O3S>1!$6|'!#iXe!#i10!{R;!|R&]f!&1a%!'4#+f2O2S>!|X1!#I#&f5O2S>3f6!#hv%3!s:&f8!s7%>3f:!#3F%Kf5!}a,]f5!+Ly%!#hgc!#hI/!#h=/!$Gx8!#g^'Hf5p!#g@&Op+03P!#g?%!#g3$!#g?~!#g?]!s+$Wg03]\S>4!-F['>5!-7a&CQ1zQ21O3S>6O1S>7!s<'aQ1]Q2DQ1zQ3HO2Q2r!sd,8O2!+AR'>9g03^=S>:!sF,;Q4_!xc+Q>!#bI%>8!sE$!x3'S><g03^dS>=!s`,>Q23!t`&2S>?!y<&1z!sk&0Q>8!sB$!sk,@g03_KS>A!sk,BQ>6!u=&3H!uS$!sS'Cg03`1S>D!sS,E!sS,>8Q1a!sS,FQ3H!s='CQ>4!';0,KO2S>G!vb-K!vb&HO1S>I!s<&!sV,]!-bw&w!sk3JO2Q2v!vn/KQ>:!sL3LQ4WQ1~Q4t!|C$v!+vE%!sY'MQ>=!sY3N!vW$K!vh&O!vh'K!t<$!w`$v!vh2PQ>A!sl3QQ>H!v<'J!vi0RQ>D!sT3S!sT,2!'>W+!sZ,TQ>J!sC&!vp&K!sf0UQ!vZ,K!vZ7!sU1VO2Q2u!vZ/W!vZ$!sL1X!vZ'q!vZ$u!vZ2Y!vZ$!sY1ZQ!vO0u!vO&u!vO2[!vO$!sa1\!vO-V!vO0]!vO$!sT1^!vO-!,c{+!sZ,_Q>V!sC&!vO&!#uQ'PO2S>`!zA-P!zA&aO1S>b!s|'O!ve1P!+Gb0!sk$cO2Q2t!ve/d!ve$!sL1e!#7U$!s4&f!vp$z!s:$t!&rc%!sd'g!vp$!sd1h!vj$P!zL&i!v{'P!tG$!v{$t!v{2j!v{$!sl1kQ>a!v{'c!v{0l!v{$!sT1m!sT,2t!sC+!sZ,nQ>c!sC&!v{$p,!+|7&>oQ!v`'!s;%!v[,!sK-pO2Q2s!vV/qQ>:!sG-rQ!vF&!&0U$s!vF2sQ>=!sT-tQ!v60s!v6&s!v62uQ>A!s\-v!v1-p!v10wQ>D!sO-x!v+-sp,1S!sP,yQ>p!s>%Q1Cf5Q5Fg03`WS>zg03a=S>{!xg'O2Q>feS>|O1S>}Q1~Q8=!$6x$!sD%S>~f=Q!sE$?0Q1~Q;\!%^<$!sE&?1fEQ5FQ>zQ!s{&!}B$Q4WeS?2O1S?3!#>k+@O2Q23f@!sK&S?4fMQ!sL%5!sL,!,-+$fH!sL+6fU!t11z!t1%_eS?7O1S?8!sc,P!sc%P!sK&S?9!#KO<!#K=9!#K7,!#Ad;!&hQ&a^S?:!$50&C!%qZ/4OO2S?;!s:%g03bJS?<!s1%c3!s-&T!%5h&?=!s\'NO2S?>O3S??!s9'!'1x%2S?@!#aX%!$6U+!%=G$!&hu$PO2S?AQ9SO3S?!$6e&!tB$Q?=Q!&i%$!s:%>!sC4!t8%MO2S?CO3!s~&?AQ?@O3S?DO3S?E!tK'U!wE%!$wxE!s+%!$7A$3O2f5Q={O4f5!#M-1!s6'9V!#MU-O4!sQ%!#Me;5Q8[!#Me\g03d2S?F!#M#T8bQ8xQ5!'Kk&O6S?G!#InH9m!s`$!#Nc$_!sr&!$tX$<lO2S?HO3!$tv&9O2S?I!'F--!$9@u!%T6-==O2S?J!#O5&!#N&G!s=9!vsW=}!vs4K!vsI=|!vs3=}Q5!|Q$LQ?J!v`e;!%uN^9mQ8C!%BU3m!${:c?I!vN0!#Q-I!#Q$0<dO2!ti&W!#Q$~!#Q$8>ag03dVS?M!#:U%?N!#:m$f2!#=6'f5O2f3!#=$+!#87+4O2f6O2Q>6Q!sg,O!#Aq&]f4Q1`O!so+zf3!sV%!so-f9!st&!sT$3l!$u;&:O2O!'@B%f6Q21!'q'%]f5!#^=+!sk%!s+>!#QlR42!&J}$f\Q1zO2fAf\f@p,1Sf]fFf;fbp+02ip+03]!#QV&i2t7!'N5$!'Z@$ti2u!s7&!ww%ui2v!s7&!x&%vi2w!s7&!'Ng$wi2x!s7%3!'Y=$xi2y!s7&!'2M$yi2z!s7&!%TM$zi2{!s7&!$Mv${i2|!s7&!'Qn$|i2}!s7&!'\;$}i2~2H!se%~i302H!tn$30i313H!']>$31i323H!'\I$32i333H2!s@%3i342r!t;$34i352q!s2%5i363H2!t2$36i373H2!tP$37i383H2!sM%8!sk'93H2!uK$39i3:2r!t+%:i3;2q!s2%;i3<3H2!v%$3<i3=3H!'R0$3=i3>3H!'RO$3>!tr'?3H!'^\$3?i3@2r!t+%@i3A2q!s2%Ai3B3H!'_;$3Bi3C3H!'_Z$3Ci3D3H!'_y$3D!s+$1i3E3H!'`X$3Ei3F2r!tY%Fi3G2q!s2%Gi3H3H!'a7$3Hi3I2H!tq%Ii3J2H!tp%J!s+$0i3K2H!to%Ki3L1r!s1$Li3M1q!s1$Mi3N2H!tl%Ni3O2H!tk%Oi3P2H!tj%!#W6$~i3Q1H!s7$QQ=y!,G:$!#Zl'Q8RQ<ZQ7UO2S?P!,$s&!#g\$?P!|E,O2eg03e3S?QQ<ZQ<eO2eQ37p-0g03f8S?R!#iw%<fO3g03fUS?S!#j@,g03gYS?T!sL-S?UO4Q!sv%?UO2!+|e,101eQ<geS?VQ::Q<iQ=x!#iO+8mO2S?WQ20Q8n!#iJ$?X!%Cn~!%Cn~!%Cn:B!#bnW8bO3S?Y!$Zh&?Z!$Z[O!,:[&!'GG%PO2S?[!#61,!$ZX/!,:c'3PO3S?\!s|$!%xw~!%xw^?]!y6~!y6^!y3Z!,83R8cO3S?^!#>n/S?_!y3C!sd$!,7c+7a!#<22!&K=~!&K=hS?`!#5G8_O2S?a!{K&bO2S?c!#5M&a!u`,S?dO2e!#4S%7b!#5K'Q!#5F+hO3Q!#5A/Q!#5<+hO3S?e!#5<+e!#5<5i!$;I$kQ=wQ::Q=zQ20Q8l!tM$!#5'~!#5'~!#5'98;!#5'N!'V5'!#4rO8>!#8t&i!#4h9!&_S+!$n\~!$n\~!$n\%!xl~!xlw!&^OJ!'\|%!#4V+f!xoP;=!|O$f!$n3=!xo~!xop!#4h8RO2S?g!#x:&!#4b%gQ7\!#C1+!#4_&]!#4_6j!#4_=jO3S?h!#4_+h!#4_5keS?iQ::Q<rQ=vQ!&pp%!ts&!$BK$<nO2S?jO2S?k!tp%!s>&oO2S?l!$V&,20Q<n!s>&mQ!,Ty%3h6S?n!tp+1OQ?jO1S?oQ79O4Q5GO3S?p!#5u~!#5u~!#5u;!#Cz-!#>7D!#[z\!#VI1!wr$qO3S?r!}%+s!#W4P!x,$tO3S?u!#W:07!#W6I!#EX01]f1!,PN,?v!yx/f2!u%&w!{d'f2!tP&x!yo&!#U$9!#F52!,P|&4S?y!t`$!#8V~!#8V^::Q?mQ?p!$4E4!#d~$!yo,!#\f?qQ5<Q?t!#\f&!w\:Q?m!+0h&g03i6S?z!}@+?jQ79!}+~!}+~!}+G?s!#ME]!zS%{!#9j6Q!#M4~!#M4f|!#M4~!#M4~!#M4d?r!#S;%}!#d|1!#M1LQ?{Q1P!#M2~!#M2xQ91g03jES?~!+Nb+9!#6T%!$z3$!#M6$@0Q9:!$Ud%?~Q8zQ20g03j_!s]+!sU'!'e-%!&+^&Q79Q1PQ9@O<!#4j`!%%n$8b!#4jB@0!#4j&S@1O4S@2Q!/CD&Q?j!/CB0Q?jQ8zQ79O1S@3O2S@4O2O2p+02Vf1g03kAS@5!sc-\Q1<f1O2S@6O2S@7Q23Q@6Q@4O2S@!$;=%!s<+!t-%!#|Z$O2S@9Q99Q@7Q@8!sJ4!'h#,PO1S@:O2S@;O2Q9;Q@7O1Q!'mG<9<!tP$6!w?&!tg%<Q@4Q@;!'jv81]Q!'l^D]!sS&!'jv41]!'jv8S@=Q?jQ?j!sZ&?jO2Q@3Q@:Q9A!yQ&!s%%!'jl?C!yH-S@>!'jM$f0O4Q@9!#4R~!#4R`!$JO6\!%N,v?r!{m$!++yH8^Q8BQ?!$Ht&!#sp-!#DjV>!tIT5V!tI+S@?!#tFH!y>'!#r=&0!#<F$@@!++$$3f1Q1]Q@@!#4G%A!#Jf+f1f2!sI%2Q5Y!}'%B!#r44f0!~#&L!-Yk%fJO3S@!#6w$!#7O~!#7O]i3R3Hx!#mO$R!}-&!/PH%O8!%+G2!#]Y%!vU%DO2S@E!#:E&a!#GN$@F!#N?,!#N4&Q!#N/0@DO1g03khS@GQ4?Q<o!sx$O1!#N>%!#Pu%!#PU/<pO4!#P}4q!#P}=qO3S@H!#P}'@H!#P}5reS@IQ::Q<vQ=u!#P}/?l!#Iy&!#Pm%sO2S@J!#Pm1o!s>&K!u_8?lO1S@L!#Ph,@M!#Ph~!#Ph~!#Ph~!#PhF?!%|U&S@N!#POP!wg$OO3S@P!#POc!#P=-?x!#P3-!t4$Q!#P3AQ!#Os~!#Osh@KQ@M!#OsatQ5<Q@O!#B/CK!#B/&Q!#On-l!#On~!#On~!#OnG@N!#On^oO2S@R!#On~!#Ony!#Ok~!#Ok~!#Okeu!#Ok$@S!#Ok\@R!#Ok~!#Ok|!#M9/l!#M92lQ!#M1$T!#M1,Q!#M++l!#K9%U!#Lz&TO2S@V!#Lz%U!#LV,l!#Lz,WQ99Q@UQ@V!sJ3!#Lj$X!#Lj%U!#LjH@<Q@TQ@X!#L__@=Q?lQ?l!#L-&l!#L-'!#KM0W!#KM~!#KM~!#KMnu!#J&S@S!#KM4!#J2]oO2S@Y!#J20Y!#J2%ZO2O2Q!#Ir6Q!#I]~!#I]dp!#IVH@F!#rU+a!#@c%[!#Fr,!#Fg9@FO1Q!#IC%s!v`$!#IC@t!#IC6u!#IC=uO3S@\!#IC+\!#IC5veS@]Q::Q<yQ=t!#IC/@J!#IC03xO2S@^!#IC1s!s>&_!uZ9JO1S@`!#IC-a!#IC~!#IC~!#IC~!#ICF@P!#IC'b!#`'Ar!#I&o@Q!#I&,!x\%c!#I&~!#I&~!#I&,_Q@a!#I&`@OQ5<Q;q!#I&C_!#I&6@J!#I&~!#I&~!#I&Hb!#I&^sO2S@d!#I&~!#I&~!#I&~!#I&~!#I&_@P!#I&%e!#I&]d!#I&~!#I&~!#I&+@J!#I&1@J!#I&%f!#I&7@J!#I&%g!#I&&fO2S@h!#>{%g!#H^+@J!#I&,iQ99Q@gQ@h!sJ3!#I&$j!#I&%g!#I&LfQ@j!#I&b@JQ@J!#od&J!#I&9i!#I&~!#I&~!#I&m!#_?$!#I&Pe!#I&osO2S@k!#I&0k!#I&%l!#I&~!#I&~!#I&J[!#I&-!#@c$m!#I&-!#FN9[!#I&'3x!v`$!#I&@w!#I&6x!#I&=xO3S@n!#I&+n!#I&5yeS@oQ::Q<}Q=s!#I&0^!#kG1zO2S@p!#I&03x!s>&q!uZ9^O1S@r!#I&-s!#I&~!#I&~!#I&~!#I&F;!$<p'@t!#kGP!wg$uO3S@v!#ICpc!#kG-!t4$w!#IC~!#IC~!#IC,qQ@s!$-PaqQ5<Q@u!#ICCq!#IC7^!#IC~!#IC~!#ICHt!#IC]!#6\$x!#IC~!#IC~!#IC~!#IC~!#IC_;!$<4%@y!#IC]x!#IC~!#IC~!#IC,^!#IC2^!#IC%z!#IC8^!#IC%{!#IC&zO2S@|!#?<%{!#Hw,^!#IC,}Q99Q@{Q@|!sJ3!#IC$~!#IC%{!#ICLzQ@~!#ICc^Q@^!#IC&^!#IC9}!#IC~!#IC~!#ICm;!$7nT@y!#ICi;s!#I9/;!%@Y$SA0!#I9~!#I9~!#I9Jm!#k=/zO2SA1!#I9-!#F]9m!#k=+zQ3x!#I9B{!#I96|!#I9=|O3SA2!#I9'A2!#I95}eSA3Q::Q=1Q=r!$_Y77\O2SA4O2Q?X!#I1'!%qp$2SA5!uR8A4O1SA6!#I1,A7!#I1~!#I1~!#I1~!#I1F8!,$&'A8Q?_!#HFb!,EF$!xB$!$NP%8h!#HF~!#HF~!#HF+A5QA7!#HF`8`!w4$c!#HFBA5!#HF6A4!#HF~!#HF~!#HFGA8!#HFX8f!#H<~!#H<~!#H<~!#H<~!#H<_8a!#H<$A:!#H<\8f!#H<~!#H<~!#H<+A4!#H<1A4!#H<$A;!#H<7A4!#H<$A<!#GZ%A;O2SA=!#;v$!s<+!so%!#H<'A>Q99QA<QA=!sJ3@:O2SA?!#H<$A<!#H<KA;QA?!#H<bA4QA4!#H<%A4!#H<8A>!#H<~!#H<~!#H<m!%#7$!#H<OA:!#jYn!#=^$!$Wi0A!$Wi%AA!#HF~!#HF~!#HFI!%5h%!uy$BO2Q?d!|}&!#Ej9B!#H>'7!s]%!#H>@~!#H>5=0!#H><=0O3SAC!#H>+C!#H>4=1eSADQ::Q=5Q=q!#H>7=!~y$!'j\%A4!#jQ0=!#CB&F!uZ9EO1SAG!#HF-H!%$\~!%$\~!%$\~!%$\U!w]%IO3SA!%]f&SAKQ?f!#H_g!t+%L!xc&9!#H_~!#H_~!#H_,FQAH!#H_`AIQ5<Q8`!#H_CF!#H_7E!#H_~!#H_~!#H_HK!#j#]!z+%M!#Hi~!#Hi~!#Hi~!#Hi~!#Hi_AJ!#Hi%N!#Hi\AM!#Hi~!#Hi~!#Hi,E!#Hi2E!#Hi%O!#Hi8E!#Hi%P!#Hi&OO2SA!0Lp%!s<+!so%!#Hi+RQ99QAPQAQ!sJ3!#Hi$S!#Hi%P!#HiLOQAS!#HicEQAE!#Hi&E!#Hi9R!#Hi~!#Hi~!#HimAJ!#HiTN!#Hin!#6b$T!#Hi0T!#Hi%U!#Hi~!#Hi~!#HiO!uy%V!#@c%B!#FH,!#F=:V!#Hq+\!se$!#Hq?=3!#Hq64!#Hq=4O3SAW!#Hq+W!#Hq55eQ::Q=;Q=p!#Hn88O2SAX!uL&E!#Hn18!ul&Y!uW9XO1SAZ!#Hn-[!#Hn~!#Hn~!#Hn~!#HnV!w]$\O3SA]!#Hn'^!#3'F!$4Ak!#I@$!tV$_!y5&L!#I@~!#I@~!#I@,YQA[!#I@a\Q5<QAI!#I@CY!#I@7X!#I@~!#I@~!#I@H^!#I@^!z+$`!#I@~!#I@~!#I@~!#I@~!#I@`]!#I@%a!#I@]`!#I@~!#I@~!#I@,X!#I@2X!#I@%b!#I@8X!#I@%c!#I@&bO2SA!#a+&c!#Ht,X!#I@,eQ99QAcQAd!sJ3!#I@$f!#I@%c!#I@LbQAf!#I@cXQAX!#I@&X!#I@9e!#I@~!#I@~!#I@n]!#I@Ta!#I@o8O2SAg!#I@0g!#I@%h!#I@~!#I@~!#I@P!uy$i!#@c%V!#I@-!#Fg9i!#I@'=!#AJ$!#I@@9!#I@6:!#I@=:O3SAj!#I@+j!#I@5;!#I@$AQ=o!#I@8>O2SAk!uL&X!#I@1>!ul&l!uW9kO1SAm!#I@-n!#I@~!#I@~!#I@~!#I@V!w]$oO3SAp!#I@'q!#3'F!#I@q!tV$r!y5&_!#I@~!#I@~!#I@,lQAn!#I@aoQ5<QA\!#I@Cl!#I@7k!#I@~!#I@~!#I@Hq!#I@^!z+$s!#I@~!#I@~!#I@~!#I@~!#I@`p!#I@%t!#I@]s!#I@~!#I@~!#I@,k!#I@2k!#I@%u!#I@8k!#I@%v!#I@&uO2SA!'g@%!s<+!so%!#I@+xQ99QAvQAw!sJ3!#I@$y!#I@%v!#I@LuQAy!#I@ckQAk!#I@&k!#I@9x!#I@~!#I@~!#I@np!#I@Tt!#I@o>O2SAz!#I@0z!#I@%{!#I@~!#I@~!#I@P!uy$|!#@c%i!#I@-!#Fg9|!#I@+8!se$!#I@@?!#I@6@!#I@=@O3SA}!#I@+}!#I@5A!#I@$EQ=n!#I@8BO2SA~!uL&k!#I@1B!ul%B0!uW9~O1SB1!#I@,B2!#I@~!#I@~!#I@~!#I@VBO2SB3O3SB4!#I@&B5!#3'F!#I@q!tV$6!y5&r!#I@~!#I@~!#I@+B0QB2!#I@`B3Q5<QAo!#I@BB0!#I@7~!#I@~!#I@~!#I@GB5!#I@^!z+$7!#I@~!#I@~!#I@~!#I@~!#I@_B4!#I@$B8!#I@\B7!#I@~!#I@~!#I@,~!#I@2~!#I@$B9!#I@8~!#I@$B:!#H^%B9O2SB;!#<k$!s<+!so%!#I@'B<Q99QB:QB;!sJ3@:O2SB=!#I@$B:!#I@KB9QB=!#I@c~QA~!#I@&~!#I@8B<!#I@~!#I@~!#I@mB4!#I@SB8!#I@oBO2SB>!#I@/B>!#I@$B?!#I@~!#I@~!#I@P!uy$@!#@c%|!#Fr,!#Fg9B@!#I@+>!se$!#I@@C!#I@6D!#I@=DO3SBA!#I@'BA!#I@5E!#I@$IQ=m!#I@8FO2SB!-eR%A~!#I@1F!ul&C!uW9BO1SBD!#I@-E!#I@~!#I@~!#I@~!#I@V!w]$FO3SBG!#I@'H!#3'F!#I@q!tV$!'f>%B6!#I@~!#I@~!#I@,CQBE!#I@aFQ5<QB3!#I@CC!#I@6BB!#I@~!#I@~!#I@HH!#I@^!z+$J!#I@~!#I@~!#I@~!#I@~!#I@`G!#I@%K!#I@]J!#I@~!#I@~!#I@+BB!#I@1BB!#I@%L!#I@7BB!#I@%M!#I@&LO2SBN!#?9%M!#Ht+BB!#I@,OQ99QBMQBN!sJ3!#I@$P!#I@%M!#I@LLQBP!#I@bBBQB!/?g&BB!#I@9O!#I@~!#I@~!#I@nG!#I@TK!#I@oFO2SBQ!#I@0Q!#I@%R!#I@~!#I@~!#I@P!uy$S!#@c%@!#I@-!#Fg9S!#I@+B!se$!#I@@G!#I@6H!#I@=HO3SBT!#I@+T!#I@5I!#I@$MQ=l!#I@8JO2SBU!uL&B!#I@1J!ul&V!uW9UO1SBW!#I@-X!#I@~!#I@~!#I@~!#I@V!w]$YO3SBZ!#I@'[!#3'F!#I@q!tV$\!y5&I!#I@~!#I@~!#I@,VQBX!#I@aYQ5<QBF!#I@CV!#I@7U!#I@~!#I@~!#I@H[!#I@^!z+$]!#I@~!#I@~!#I@~!#I@~!#I@`Z!#I@%^!#I@]]!#I@~!#I@~!#I@,U!#I@2U!#I@%_!#I@8U!#I@%`!#I@&_O2SBa!#?9%`!#Ht,U!#I@,bQ99QB`QBa!sJ3!#I@$c!#I@%`!#I@L_QBc!#I@cUQBU!#I@&U!#I@9b!#I@~!#I@~!#I@nZ!#I@T^!#I@oJO2SBd!#I@0!&9~$SBe!#I@~!#I@~!#I@P!uy$f!#@c%S!#I@-!#Fg9f!#I@+F!se$!#I@@K!#I@6L!#I@=LO3SBg!#I@+g!#I@5M!#I@$QQ=k!#I@72nO2SBh!uL%!#IU'NO2SBi!#IM02n!s>&j!ud9hO1SBk!#IM-l!#IM~!#IM~!#IM~!#IMU!wj%mO3SBn!#IM'o!#<UF!#J8+!x$$pO3SBq!#Ift!to%!$X\%!#Ix$!t>$s!#Ip~!#Ip~!#Ip,jQBl!#IpamQ5<QBp!#IpCj!#Ip7h!#Ip~!#Ip~!#IpHo!#Ip]!z6%t!#Ip~!#Ip~!#Ip~!#Ip~!#Ip`n!#Ip%u!#Ip]t!#Ip~!#Ip~!#Ip,h!#Ip2h!#Ip%v!#Ip8h!#Ip%w!#Ip&vO2SBx!#?i%w!#IL,h!#Ip,yQ99QBwQBx!sJ3!#Ip$z!#Ip%w!#IpLvQBz!#IpchQBh!#Ip&h!#Ip9y!#Ip~!#Ip~!#Ipnn!#IpTu!#Ipn!#6b${!#Ip0!'Oa$SB|!#Ip~!#Ip~!#IpO!uy%}!#@m&Q?a!#@n%!$41-!#G=:}!#I{+N!2YU$!#I{?O!#I{6P!#I{=PO3SC0!#I{'C0!#I{5Q!#I{$UQ=j!#l=8RO2SC1!#LI%U!#l=1R!#Li$C2!uW8C1O1SC3!#In,C4!#l=~!#l=~!#l=~!#l=V!w]$5O3SC6!#In&C!#V$G!#l=q!tV$!+cF%B\!#IK~!#IK~!#IK+C2QC4!#IK`C5Q5<QBY!#IKBC2!#IK6C1!#IK~!#IK~!#IKGC7!#l=^!z+$9!#IK~!#IK~!#IK~!#IK~!#IK_C6!#IK$C!&1R]C9!#IK~!#IK~!#IK+C1!#IK1C1!#IK$C!&1R8C1!#IK$C!&0p&C;O2SC!&1R%C!&1-,C1!#IK+C>Q99QC<QC=!sJ3@:O2SC!&1R%C!&1RLC;QC!&1RcC1QC!'j+&C1!#IK8C!&1R~!&1R~!&1RnC6!#IKSC!&1Ro!#6b$!&1R0C!&1R%C!&1R~!&1R~!&1RP!uy%!$VK%Bf!#Fr,!#Fg:!&1Z+=J!se$!#I@@S!#I@6T!#I@=TO3SC!&1Z+C!&1Z6U!#I@$XQ=i!#I@73FO2SCD!uL&h!#I@0!,>G$2SCE!uW9DO1SCF!#I@-G!#I@~!#I@~!#I@~!#I@U!w]%HO3SC!%c/&SCJ!#UPF!#I@p!tV%K!y5&!${3~!${3~!${3,CEQCG!#I@aHQ5<QBm!#I@CE!#I@7D!#I@~!#I@~!#I@HJ!#I@]!z+%L!#I@~!#I@~!#I@~!#I@~!#I@`I!#I@%M!#I@]L!#I@~!#I@~!#I@,D!#I@2D!#I@%N!#I@8D!#I@%O!#I@&NO2SCP!#?9%O!#Ht,D!#I@,QQ99QCOQCP!sJ3!#I@$R!#I@%O!#I@LNQCR!#I@cDQCD!#I@&D!#I@9Q!#I@~!#I@~!#I@nI!#I@TM!#I@n!#6b$S!#I@0!,5I%CT!#I@~!#I@~!#I@O!uy%!$VK&}!#I@-!#Fg9U!#I@'2n!se$!#I@@V!#I@6W!#I@=WO3SCV!#I@+V!#I@5X!#I@$[Q=h!#I@/@!3\u%C1!#I30!,_t$2SCW!uJ8@pO1SCX!#I3-Y!'a;~!'a;~!'a;~!'a;G!-~k&SCZ!#TwF!#Hrk@!+TL%C8!#Hh~!#Hh~!#Hh,WQCY!#Hh`@uQ5<QC5!#HhCW!#Hh6@p!#Hh~!#Hh~!#HhH!+zD^<zO2SC[!#Hh~!#Hh~!#Hh~!#Hh~!#Hh_@v!#Hh%\!#Hh][!#Hh~!#Hh~!#Hh+@!4md1Q@p!#Hh%]!#Hh7@p!#Hh%^!#Hh&]O2SC_!#>a%^!#HD+@p!#Hh,`Q99QC^QC_!sJ3!#Hh$a!#Hh%^!#HhL]QCa!'>lcpQ@p!'>l&p!#Hh9`!#Hh~!#Hh~!#Hhm!'U%$!#HhP\!#Hhn!#6b$b!#Hh0b!#Hh%c!#Hh~!#Hh~!#HhIA!$2k%C!$x&-!#F99A1!#jw+R!vU$!#H]@Y!#H]6Z!#H]=ZO3SCd!#H]+d!#H]5[!#H]$_Q=g!$598\O2SCe!uL&D!$591\!#KK%f!#K68eO1SCg!#Hj-h!$59~!$59~!$59~!$59V!w]$iO3SC!19F'Ck!#TbF!$59q!tV$!+S`%CK!#I5~!#I5~!#I5,fQCh!#jwaiQ5<QCH!#I5Cf!#jw7e!#I5~!#I5~!#I5Hk!$59^!z+$m!#jw~!#jw~!#jw~!#jw~!#jw`j!#I5%n!#I5]m!#jw~!#jw~!#jw,e!#jw2e!#I5%o!#jw8e!#I5%p!#I5&oO2SCq!#?9%p!#jS,e!#I5,rQ99QCpQCq!sJ3!#I5$s!#I5%p!#I5LoQCs!#jwceQCe!#jw&e!#I59r!#jw~!#jw~!#jwnj!#I5Tn!#I5n!#6b$t!#I50!$an$SCu!#jw~!#jw~!#jwO!uy%!-/T%C!$U,-!#Fg:v!#I@'3F!se$!#I@@]!#I@6^!#I@=^O3SCw!#I@+w!#I@5_!#I@$bQ=f!#I@%!,]L$Ce!#I'0!-JE$2SCx!uB88mO1SCy!#I'-z!#I'~!#I'~!#I'~Q?Z!~$G!#H=k!2#B&Cl!#H3~!#H3~!#H3,xQCz!#H3`8bQ5<QCi!#H3Cx!#H368mQ79Q!,`6~!,`6~!,`6f?Y!#Bu%{!#Bu\?!#e+~!#e+~!#e+,8m!#Bu18m!#Bu%|!#Bu78m!#Bu%}!#Bu&|O2SC~!#8n%}!#BQ+8m!#Bu+D0Q99QC}QC!sJ4@:O2SD1!#Bu%}!#BuL|QD1!#Bub8mQ8m!#Bu%8m!#Bu8D0!#Bu~!#Bu~!#Bum?Y!#BuT{!#Bun1PO2SD2!#Bu/D!29,%D3!#Bu~!#Bu~!#BuC!,jF$Cv!#Bb-!#@F8?b!#d|+\!}0%!#Bb?`!#Bb6a!#Bb=aO3SD4!#Bb'D4!#Bb5b!#Bb$e!/N%%!#=S'B!&q]%!#e+&1pO2SD5!#d|1N!s>&6!$uh8iO1SD7!#Bw,D8!#d|~!#d|~!#d|~!#d|FB!1r|'D9!#;tF!#eN'!wg%:O3SD;!#CeoB!-I,%1]f2!t4$!#Cl~!#Cl~!#Cl+D6QD8!#Cl`BpQ5<QD:!#ClBD6!#Cl6Bi!#dy~!#dy~!#dyGD9!#dy^NO2SD<!#dy~!#dy~!#dy~!#dy~!#dy_Bq!#I&$D=!#I&\D<!#I&~!#I&~!#I&+Bi!%=Y2i!#I&$D>!#I&7Bi!#I&$D?!#HH%D>O2SD!/WQ%!s<+!so%!#I&+AQ99QD?QD@!sJ3!#I&$B!#I&$D?!#I&KD>QDB!%=YciQBi!%=Y&i!#I&9A!#I&~!#I&~!#I&m!%Sx$!#I&OD=!#dyoNO2SDC!#I&0!-Y7%DD!#dy~!#dy~!#dyIB!&lh%!#e%$!#@`,!}&$!#Fa9~!#I:'1!%^L$!#I:@c!#I:6d!#I:=dO3SDE!#I:+E!#I:5ee!/]i;!s$7g03lHSDF!t?/!/U[$!tB$O2SDGQ<fQ6{QDGQ<h!s/'j!s/'q!s/'u!s/'x!s/'|!s/&=0!s/'4!s/':!s/'@!s/'D!s/'H!s/'L!s/'P!s/'T!s/'W!s/'Z!s/'^!s/'a!s/'dQ4|QDGO1SDH!/D/6!s$9SDIO4SDJeQDJQ6vQ:\!s%$]Q1CO2SDKQ9BO2SDLQDLQ:\Q!s7$p-0f0!sM+p-0f1g03mQSDM!3GQ%:_Q1=Q9BQ!21g'!/Gl$L!/Gl~!/GlWIQ!/Gl-JO!/GlP!sV$@!s0+>!s0'!/Gl'J!/Gl,f1O2f0O2O1f!2Wo$3S1si3T1kn200112\00012113S13Ti3U1a!s?%3U!s?&2\12^pB013USDNQ:_!wV%Q:_!wQ%!/G/$O4!2r=+SDO!y6$L!sS7_Q<nO4Q79O4SDP!sN@o!sN+Q!sN@s!sN+R!sN?3x!sN+S!sN?7\!sN+T!sN=RQ1`O4Q4OO4SDU!sv?=2!sv+V!sN@8!sN+W!sN@>!sN+X!sN@B!sN+Y!sN@F!sN+Z!sN@J!sN+[!sN?2!xN,\!sv@R!sN+]!w~@!tn,^!xv@z!sN+_!tF@!xN,`!sN?1P!sN+a!sv@N!sN+bQ4|QDLO1SDcO3SDdO3SDeO3SDfO3SDgO3SDhO3SDiO3SDjO3SDkO3SDlO3SDmO3SDnO3SDoO3SDpO3SDqO3SDrO3SDsO3SDtO3SDuO3SDvg03nVSDw!#5S%5vQ5yQ3I!,{G'8z!}G+1SDxf!,v:&DxO!&yxa!/~1%n!#SwB2!,}K,!,|n&!#T1'!-{X&zO2Q!/26&!-{U-z!4KQ$!6`A&zO2SDy!-db,!-{R&zO2!/2-/D!4vz%Dy!/2-/!-{T'!t>$!/1q,!sV%0QDy!-{Q/!-{N'!sV$!/1:&5u!-{K,!-{H'!sI0Dy!-{E-Q5u!s;%Q1CQ>5Q>9Q>;Q><Q>>Q>@Q>BQ>CQ>EQ!/2,4!3Gg%!v:+!s7$!v9+x!v9$!3H4'Dz!v80!sc+!v70z!v7&z!v73!t:,!v6/!/Ec%Dz!v63!sU,!v5+x!v51!sH5DzQ5w!v3,x!s:&1CQ>GQ>KQ>LQ>MQ>NQ>PQ>QQ>RQ>SQ!/1H2UQ>WQ>XQ>YQ>ZQ>[Q>\Q>]Q>^Q!/-I2`Q>dQ>eQ>gQ>hQ>jQ>kQ>lQ>mQ!/&v2oQ>qQ>rQ>sQ>tQ>uQ>vQ>wQ>xQ!/$G0Q>}Q>~Q?0Q?1Q?3Q?4Q?5Q?6Q?8Q?9f]Q?7O!2qW+f!/fN$fX!w1&fe!sF2`!sF%`!sF&!#Mu0!#N5-!#Mo9!#Mi,!0'2D!04m$!-~Z'!-|W';B!-|t'!-~n'?;!sF,!-}y&!-}{-!-}b'!05['!/#=&Q??!s/'CQ?D!#@L,!-};%!tU2!06;+R!tg3?;O3Q!/#G4!/#-5L!u8,!072,!-~]&!-~_5!-~aE9Yf9!#5g&!1VZ,!s8&!1Vj+[!sM/O!06|-!/#$'!1t&/!sR-!s42!tZ1;F!tN03!tq1!tT3]!t$?O!/N]Z!/#'K`!/#';1!6%K$!s3&[O2SD{!-{Fd!2g2B?HQ8BQ=!-,96!uwQ!-~/Hg03oaSD|Q!#_f'9`!-|R$;nO3!-~J59qO3Q?H!/&%~!/&%111Q=6O1SD}O2SD~!#X7GD~!vd~!vd5!vY-J!vT88^O3QD~!/,W~!/,W27O2SE0!vL'!0?|G!uza!|Y/?LQE0!udO!x;@{!/&|9!vAV>1Q5!3;^,>0O3SE1!yjH!s[%E1!|$%!sl+>1!s/&!|S%9q!2v8$;nO3!2is,O!0@s~!0{U0!#<=C!/+I'4!#Bo&Pf9O2f5!/'X0:Q!/?B$!#=w$!/+='4?Q1]f6!/'j$!-E,+!/+J'5!/'|%!/,;,!2hH&!sq31]f8!/,016O2f;!sd2xf?!s\-f:!sT,7!0B>$!sT,!sG$;!/,>$!#c&'!4i4$SE2Q1]f9!s3&3!#`G'E3!u=1E!4i_%f:f!4iB02O!#zI4!s+G!#cz'!s+$!0{ZSf0Q23fl!#Eg$!#B\$^O2fCf^feflfBp,1Sf_fffmfHf=fdf<fkf;frp+03nO!#e<i3!/+m'V3H!zq%3Vi3W3H!s@&Wi3X3H3!s@%Xi3Y3H4!s@%Yi3Z3H4!s@%Zi3[2r!/%[$[i3\2q!s2%\i3]3H50!s3$]i3^3H4!/&i$^i3_3H4!|-$3_!sk'`3H4!/&k$`i3a2r!/&I$ai3b2q!s2%bi3c3H4!t,%ci3d3H4!s@%di3e3H4!/&p$e!tr'f3H4!/+\$f!s+$!sR%5i3g3H4!tf%gi3h3H3!tf%hi3i3H!//8%i!s+$Xi3j3H3!tf%j!s+$:!s+$;i3k3H!/18$3ki3l3H!t-&li3m3H!/1t$3m!s+$Wi3n3H!/2Q$3n!s+$!wm$3Ai3o3H!/2{$3oi3p3H2!tZ%pi3q3H!#3J$3!/,d$Vi3r3H!/4<$3!/-&$!x7%G!s+$!s>%!wZ%!s]%!tQ%!sv%L!s+$M!s+$!yQ$3!yQ$!/0{&!s+$?O:Q!#c@CG!#c@~!#c@WDQ!#c@-E!#c@QE!#c@'E!#c@'E!#c@-E!#c@,SE4!3UT8O2SE5eQ!s&&SE6Q6vQDLQDNQDPQDuQ!#Xc&!%_]%_!-`t%@3p,3HFR!$}x&3O2SE7Q@1!#~l~!#~l|!#@pV>Q5<Q!-j4'!#GqA!-\-$!-La+!$#$D1~!0nE$@!'@+%@A!%G/%_O2SE8!#8O%!5:|+!3`S~!3`Sg!}X>E4!/&Q$E9!-Jf%Q79!zZ%:eQ!s&&SE;!zZ-QQDt!zZ6l!zZ0!zO~!zO~!zObu!zOH!-:j%!zOXY!zO&ZQ!zE~!zE~!zE9E9!-/]%!z:+<eQ!s&&SE=!z:-RQDs!z:5!,|p$!z:~!z:~!z:j!-,''!z:Be!z:]!+8w%@l!z:~!z:~!z:>s!z:0>eQ!s&&SE?!z:-SQDr!z:6^!z:~!z:~!z:n;!#<wH!,\q%!z:W;!$Ih%A0!z:~!z:~!z:=!,Qn$!z:+@eQ!s&&SEA!z:-TQDq!z:5!,G[$!z:~!z:~!z:j!,OD'!sSA!,Bo%!z:WA!']9&A!z:~!z:~!z:=!,7j$!z:+BeQ!s&&SEC!z:-UQDp!z:-!4E_&Q4OQ8{fs!$dA&{!#|~h!&$[%QO2SED!xJ+!#}1D3Q!49/L!{j~!{jt!4,|B!#cK%KQED!3w;%!4-/Q8N!#^@%8M!vc$!4,{~!4,{z!#LNA!3F'1O2SEEeQ!s&&SEF!{S-VQDo!#6g5E!#6g~!#6g~!#6gk!,=L'!#6gAN!#6g\T!#6g%U!#6g~!#6g~!#6g:!+}`$!#6g'GeQ!s&'!z7,WQDn!z76X!z7~!z7~!z7o]!z7Ia!z7]!%+]%Ah!z7~!z7~!z7>8!z70HeQ!s&'!z7,XQDm!z76k!z7~!z7~!z7op!z7It!z7]!#r&%A{!z7~!z7~!z7>>!z70IeQ!s&'!z7,YQDl!z76~!z7~!z7~!z7n!+D['!sSA!+7R%!z7WB>!z7%B?!z7~!z7~!z7>B!z70JeQ!s&'!z7,ZQDk!z75!'y?$!z7~!z7~!z7kG!z7IK!z7]!-gi%BR!z7~!z7~!z7>F!z70KeQ!s&'!z7,[QDj!z76U!z7~!z7~!z7oZ!z7I^!z7]d!z7&e!z7~!z7~!z7>J!z70LeQ!s&'!z7,\QDi!z76h!z7~!z7~!z7on!z7Iu!z7]{!z7&|!z7~!z7~!z7=2!#~m0MeQ!s&'!z7,]QDh!z75!'#A$!z7~!z7~!z7j!'/T'!sSAC!#i-\C!#i-%C!#i-~!#i-~!#i-;!&o>$!z7+NeQ!s&'!z7,^QDg!z76D!z7~!z7~!z7oI!z7IM!z7]!++8%CT!#wS~!#wS~!#wS;!#Cj0OeQ!s&'!z7,_QDf!#~d5p!$,x~!$,x~!$,xlv!z7I\!z7]b!z7&c!$,x~!$,x~!$,x;z!z70PeQ!s&'!z7,`QDe!#5H5e!#5H~!#5H~!#5Hlj!z7In!z7]!0uv%Cu!#<Y~!#<Y~!#<Y;!#~a0QeQ!s&'!z7,aQDd!z75!%le$!$CV~!$CV~!$CVhY!z7I{!z7\D2!z7%D3!z7~!z7~!z7=!%b3$!z7+ReQ!s&'!z7,bQDc!#R45i!#R4~!#R4~!#R4lq!z7H!%R:%!z7X!3^A%DD!#5H~!#5H~!#5H;N!z70SeQ!s&':1!z7%O2SET!4J++!s$Ag040DSEU!t>&E!%E'$LQDOQDvO3SEVO3SEWeQEWQ5FQ4~!%5M$EXQEVO2Q1GQEXg041JSEYQ26g042QSEZQ4K!s%~!s%V7lO1SE!1W9'!s$ySE\Q5GQ6{Q37Q7X!s/,4|Q37!$_c$SE]Q6{Q1?Q:]O1Q8TQ:]!53h+!sA6m!$9n$!s<&!sk'^g043eSE_Q34Q:`Q<Cg0451SE`Q!$bg~!$bgSE!$bg/FO!$bgAO2SEaQDIO5O7Q!z:%bdQEbg045QSEcp,2fxQ26QEZQE\QE]QE^!uu%QDI!%HA,!ur~!urMF!ur0G!urCSEdQ6|!$e\+!sW$@!s0+>!s0'!$e\'G!x}$4SEeQ6~Q!5xv'HQ36g046\SEfQ7SQ3:O1SEgQ6{!yf$5!%>v$!s4,!%>|'Eh!s<'_!sE-NO1SEi!s7-OO1SEj!s7'!4In&<nO1O2SEk!sP,77O1SEl!s7-8O1SEm!s7&:V!s@'R!ss+g047eSEnQ1y!4Jq,!1a=&D}!|v'o!t;%pO2!4Y,$Eq!t^-3!sa,=F!sO%r!4Jb,Es!sR'm!s[,!tA%Er!sw+t!sw9<!tH&u!sw/v!sn3!u1511Q3X!#3-+w!sl%x!t=+y!tY4k!sB+z!t,<=R!sn%{!sR+|!u,0E{!tu,!s?1p!s?;k!s?4Ep!s/'{!v2:z!tT%}!sz8U!vC&~!sc93x!sc$F0!sc5SQ1K!zh,!tm%x!sM55Q7M!{7/7N!s40O!s40P!}<%:]!}<,SF!#4;:!s$DSF2Q6{g048mSF3g04:3SF4!%JK$Q79QE|!1tD$F3Q!s=%1P!s=$z!s=2=\!s=$y!s=2<z!s=$v!s=23F!s=$t!sk3R!s=$s!s=22n!s=$q!sT3J!s=$k!s=3!t&$F0!s=3B!sT$}!s=3>!s=$x!s=38!s=$u!s=32!s=$r!s=27!us$!4S>&!u\,xQ79!4S#'!v2,s!s=$Y!s=3o!s=$Z!s=3!us$:W!4S>$F3!#6z-SF5!xH?6QE[Q!24:2Q!1oI0!s%R3{O1!s$GSF7O1SF8!uC%!2801!s=8d!s=9e!s=9f!s=9g!s=9h!s=/!27w'!27f7!v;%F!9BM$F9!s\,AQ!1}|4!sF-!1}|3!sB8M!s=9N!s=9O!s=876!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9!z097!yl97!yl97!yl:P!s=%!2@#:!s$cSF:!tA$cQ<e!s/&7b!s/']!sA'p!s/'t!s/'w!s/'{!s/'~!s/&=3!s/'9!s/'?!s/'C!s/'G!s/'K!s/'O!s/'S!s/'V!s/'Y!s/'!t^'=`!s/'cQ4|Q<cO!#<VGSF;!s/%Q6!%pI&<cO2SF<Q!1yc$!uj%7b!#7z%<O1SF=O3QF;!sX&DLQ:]O2SF!wh$!s4$QDUQ7m!x#%!s=0O!#N:'!st%>!#Mw%F?O9SF@Q:8!#Rx%5FQ:\g04;9SFAQ4~!4uC$2SFBQ:_Q!s9,Q!s[$O4SFC!#R~$FBg04<BSFD!#K~+5G!#L%%!#N~,Q!#Ny$EdO2SFEQDIO5SFFQ!4vU&8QFCO3dQ5Hg04=CSFGQ16f0O1Q16f1!%Vs$1!s:$2O1f1f0!4zN'3\f3f2O2!s/%!7#U$FH!%>J-Q3\!8t-%!s/$0O2!sc&6f3O1!sA$!1ZF&FIQF!1ad$6f4O1!t$$!sB&g04=a!8zC%3f0n20!%vM&12!s-%0i3s2b2pB013si3t2b1!s2$tpB012^SFJQ!uM4FIpB113s!s+$tpB1!sO$Kf0Q1<Q35Q1OQ34O1SFL!$f#%34O!5`M&3\!sK%!uO$Q1<QFLO2O3d!5nl$39SFMf6f5f4f3f2Q8vQEXQEV!s+$!#X_&!%7G$J!%7G~!%7GWGQ!#Pj-HO!%7GPH!#Pi'H!#Pi'H!#Pi-!8#I$!%7G%FNf0O3i3u1l!wu$uSFOf1QEY!{76FFO7f0O6ON!6@B+1~g04>ESFPQFNg04?JSFQQF@O1SFR!zg%~Q16Q15O1SFSQ1GQ37g04@NSFTf0g04AUSFUg04B]Q:`g04CeO2SFVQF!,,W$7XO3SFW!xd$=Q1H!{3%SFX!4{g%L!{\'Y!%ED+3L!tf%DhSFZ!%}G%IQFNQF@O4!6B9:!8+r%3!8+r$SF[!sC'f0Q!4te$!uW$ElSF\!uW&]O2O1g04FnSF^QF!3}=$g04H5SF_!sJ&`O!6NZ$O!7e@%!{u$2O!7C%,1~QFP!zK&K!zK~!zKYH!zK0I!zKRI!zK+I!zK+I!zK/I!zK0aQ!yK,FSQ!xe+!x\+M!x\'b!x\2Q!xW+JQFa!xW@K!xW&J!xW&c!xW5aQ!xJ%QF^QFa!s|&!x89!6I5OM!tI&L!tI&!6geV3K!6I5<JO!6I5SK!wG$!6I56M!6I5<M!6I56KO1!6I5@F!6ge8!{i2M!{i~!{iYJ!{i0K!{iRK!{i+K!{i+K!{i/K!{i0f!{iCO!{i'g!{i<LQFf!{i5Fd!{O5f!{O/f!sb&!{O3!we0N!we~!weYK!we0L!weRL!we+L!we+L!we/L!we0hQFRf1!we51H!#B^$!wk&P!wk'i!wk<MQFh!#4V?!8;W%3!8;W$SFj!x,+1!x,'h!x,/h!s|&!x,1!#4NOQ!tA&P!tA&k!#4NVO!#4N<N!#4NTO!#4N;Q!#4N<Q!#4N6O!#4NCl!#4N7!{a+P!{a~!{aYM!{a0N!{aRN!{a+N!{a+N!{a/N!{a0mQFRf3!{a86!{a-S!{a'n!{a<!vo'Q!vo~!voYN!vo0O!voRO!vo+O!vo+O!vo/O!vo0o!#7J5k!~C+4!~C'o!~C/o!v^%!~C3!wY57!wY-T!wY'p!wY<Q!wY&R!wY~!wYYO!wY0P!wYRP!wY+P!wY+P!wY/P!wY0q!#78?!8GE%3!8GE$SFr!ws+5!ws'q!ws/q!sS%!ws0!#76OU!t?&T!t?&s!#76VS!#76<R!#76TS!#76;U!#76<U!#766S!#76Ct!#768!{O19!{O-V!{O'u!{O<T!{O&U!{O~!{OYR!{O0S!{ORS!{O+S!{O+S!{O/S!{O0v!#4&5s!{5+8!{5'v!{5/v!v^%!{51!vz/U!vz&V!vz~!vzYS!vz0T!vzRT!vz+T!vz+T!vz/T!vz0w!#3K?V!~2&U!~2&x!w<+9!w<'w!w</w!sS%!w<-!#3IOY!t=&X!t=&y!#3IVW!#3I<V!#3ITW!#3I;Y!#3I<Y!#3I6W!#3ICz!#3I8!zp'W!zp&X!zp~!zpYU!zp0V!zpRV!zp+V!zp+V!zp/V!zp0{!~l6y!zV+!5VY&!vI%Y!vI~!vIYV!vI0W!vIRW!vI+W!vI+W!vI/W!vI0|!}R/|!yR%!}R/!}=:Z!}=&!9qO$SF}!v|+=!|#$:O1SF~g04I8SG0Q!s%U!t'%?og04J:SG1Q79Q1hO2SG2O3Q@LQ!s9&|O2SG3O3Q@`!s9%!uY%!sK$r!sK'qO2SG4O3QA6!s9'aO2SG5O3SG6QAG!s<'!6Bq$=FO2SG7O2SG8O3QAZ!sE1<oO2SG9O2SG:O3QAm!sE1EwO2SG;O2SG<O3QB1!sd2zO2SG=O2SG>O3QBD!sE13xO2SG?O2SG@O3QBW!sd2nO2SGAO2SGBO3QBk!sE+Q2r!tP+!to$C!&M_$GD!56b$GEO2SGFO3QC3!s[,1wQG7!sO&G!&/o$GHO2SGIO3QCF!t+0!sO+J!sx&KO2SGLO3QCX!sx1!6q]%GM!sx&NO2SGOO3QCg!sx1;!sO&P!sx&QO2SGRO3QCy!sO1A!sO&S!sO&TO2SGUO3QD7!ux7=RO2SGV!s[&W!s[&XO2SGY!{B+SGZ!&sj'!#31/!{32!#31'Z!#31~!#31WW!#31/X!#31QX!#31'X!#31'X!#31-X!#31-G[QEg!#31&G[!}W%F6!#31C[!#31%Z!#31$G\!v|+>QF~!~yV!~|&ZQ?oQ!~l+!~a3X!~a+!~V'!~K$]!~K$!~4'!}u'!}^'!}G'!}0'!|q'!|D'!{{'!{Z'!{9'!zp'!zO'!yz,!#=`$ef0O1QGZQFJQ!#x^';QF!-Ho&3:!#xV2;!#xV+~O!#xV-!#JG&I!sM$:!:R5&<!sj$dO3SG^QF~O3Q8vQ1=QF~Q1=!w`;]!w`&\!w`&_!w`+@f0!w\V!w_&\!w_'SG`!wb'SGa!we0ZO2SGbO3SGc!wk'SGd!wn,e!wn'SGf!wq'SGg!wt'SGh!ww'SGi!wz'SGj!w}'SGk!x$'SGl!x''SGm!x-'SGn!x1'SGo!x4'SGp!x7'SGq!x:'SGr!x=&i3v1bpB013v!7~T%O6!v|;!7\Z%3!7\Z%G!#KU+?Q3;!vzV!v}&[!{^@Y!{^9t!{^~!{^7g04K7SGu!#IOL_!vM&^!vM&v!#IOV]!#IO<\!#IOT]O1O1SGw!#IR7_!#IR<_!#IR6]!#IRBGx!#IR2SGyf@QGu!vZD^!vZ&!:/w$SGz!z%+A!8-9+!vkT\!vk=[!up11HfA!6$W$G{!:>h/G|!sK3BO2SG}!6$W$G~!sD3DO2SH0!6$T-H1!sJ3GO2SH2Q3JO3SH!tS4MO2SH4!x2,\!x2$H5!t}5O!#Y]'!:114!sH%R!sH/!x@5!8q[$1~Q!:=C-BO3Q3VO2!xU<H6!xU'QGrQ::!xB0!#7%-Q3;Q!#4#'!x%LQGr!wg%9SH7!x,-!sq$!x-+ZO2SH8O3SH9!uk0@!x4%H:!x40H;!sK3BO2SH!6,e%H=!sD3!x4$!6,b/H?!sJ3!x4$@!x4&A!sD3!x4$B!x4,[!x4%CO3SHD!sS3!x7,]!x7&SHE!sK3R!sK/!x:$SHF!x=0[O1O2SHG!x@3AO3SHH!vf,0!s%V!tF%!#7^>[!#7^-SHI!#7a'HJ!#;Q'HK!#;Q'HL!#;Q'HM!#;Q'HN!#;Q'HO!#;Q'HP!#;Q'HQ!#;Q'HR!#;Q'HS!#;Q'HT!#;Q'HU!#;Q'HV!#;Q'HWQ!:ES,HX!{P'SHYO2SH!yo$[O2SH\O2SH]O2SH^O2SH_O2SH`O2SHaO2f0Q::QH7QHag04KQSHb!{AFp,!9J+49ROM_local!:5d4!9=I&!2+q%QGq!w/$QBiQGYQ!tA~!tA-p!tA%8mQGU!tA~!tA/o!tA%CeQGR!tA~!tA/n!tA%@pQGO!tA~!tA/m!u\&DQGL!tA~!tA/l!tA&1QGI!tA~!tA/k!zp&hQGF!tA~!tA/j!tA&UQGB!tA~!tA/i!tA&BQG@!tA~!tA/h!tA%A~QG>!tA~!tA/g!tA&kQG<!tA~!tA/f!tA&XQG:!tA~!tA/e!tA&EQG8!tA~!tA/d!tA&4QG5!tA~!tA/c!#5G%^QG4!tA~!tA/a!tA&JQGb!tA~!tA/`!tA%?lQG3!tA~!tA,p+03\!tC&jQG2p+03Yp+03XQ8vQ9BQ79Q9B!8k;&0Q8m!2-B$!'MF%j!6qW'SHcQD!'m;-?j!sP+HcQ8n!#H[$p!$T:$Hd!%310P!#bN'HeQ!'31$GA!3GY,QGS!#A,&!#A3&f!%3g%!%4,/!%3g94v!#dP'Hg!sx'!7W//GM!t-3h!%4?54P!#ei'Hi!s`'7O2SHj!sq-J!sq3k!s_$!#eP%Hl!sN';!tO0P!s\3m!s\$!#e$%Hn!sN'V!s\0W!s\3o!s\$!#hX%Hp!sN'C!s\0D!s\3q!%6^%4v!uW,rQ!uL0!7Nl1SHs!%7@&!%74E!75n:!%7KU!'{#$!&b]OD;!%7K,!tAWr!tAT?!-;c+!%8hF!|n+D2!&c~31pO2SHt!|i-@@!sK47aO2SHu!|s'!%9EASHv!s/$!%9H~!%9H9QE`Q1@QG2O2SHwg04LjSHxQ7!#sr%HyO6OF!#4/A!2-^'Q?l!#4/,z!#4/4!sP&Hz!#4/3{!#4//HeQ!#3WOHgQ!#3#7HiQHkQHlQHmQHnQHoQHpQ!|l+HrQ!|D~!|DG!&dRN!|Dj!tAO!|D_!&es+!|:4!sA-!|0M|!s/$!|0~!|0C3O2SH}Q!|'&|O2SH~!|'E!1mF+Q@J!|',I0!|'4!sP'I0!|'3I1!|'~!|'~!|'a!&fCO!|'i!tAP!|'_!&gd+!|'4!sA-!|'LI!34&$!|'~!|'CbO2SI3!|'%p!#e5%I4!|,F!1TI'Q@^!|,-5!|,5!sP&I5!|,46!|,~!|,~!|,a!&h6O!|,i!tAP!|,^!&iW,!|,3!sA/!|,M!tB%!|,~!|,C4O2SI8!#92&qO2SI9!|'EA4!|'+A4!|'-:!|'4!sP'I:!|'4;!|'~!|'~!|'a!&j#O!|'i!tAP!|'^!&kH,!|'3!sA/!|'M!s5%!|'~!|'C5O2SI=!|''aO2SI>!|'FE!|',E!|'-?!|'5!sP&I?!|'2!|$~!|$~!|$a!&c@O!|$i!tAP!|$_!&da+!|$4!sA-!|$K!s+$!{}~!{}C8O2!{z&G7O2SI@!{zFX!{z,X!{z-A!{z5!sP&IA!{z~!{z~!{zq!&e'N!{zj!tAO!{z_!&fL+!{z4!sA-!{z~!{zp:!{z,9O2SIB!{zFk!{z,k!{z-C!{z5!sP&IC!{z~!{z~!{zq!&fnN!{zj!tAO!{z_!&h7+!{z4!sA-!{z~!{zp<!{z,;O2SID!{zF!+AY+A~!{z-E!{z5!sP&IE!{z~!{z~!{zp!&hYO!{zi!tAP!{z^!&iz,!{z3!sA/!{z~!{zp>!{z,=O2SIF!{zE!/m}&!/WV$!{z,G!{z4!sP'IG!{z~!{z~!{zq!&jDN!{zj!tAO!{z_!&ke+!{z4!sA-!{z~!{zp@!{z,?O2SIH!{zFU!{z,U!{z-I!{z5!sP&II!{z~!{z~!{zq!&l/N!{zj!tAO!{z_!&mP+!{z4!sA-!{z~!{zpB!{z,AO2SIJ!{zF!/;A'QBh!{z-K!{z5!sP&IK!{z~!{z~!{zq!&mrN!{zj!tAO!{z_!&o;+!{z4!sA-!{z~!{zpF!{z,EO2SIL!{zE!-y@&!-bq$!{z,M!{z4!sP'IM!{z~!{z~!{zp!&o]O!{zi!tAP!{z^!&p~,!{z3!sA/!{z~!{zpI!{z,HO2SIN!{zFD!{z,D!{z-O!{z5!sP&IO!{z~!{z~!{zq!&qHN!{zj!tAO!{z_!&ri+!{z4!sA-!{z~!{zpL!{z,KO2SIP!$1dEp!{z+@p!{z-Q!$1d4!sP&IQ!{z~!{z~!{zp!&s3O!$:hi!tAO!{z_!&tT+!{z4!sA-!{z~!{zpO!{z,NO2SIR!#8vEe!#8v+e!{z-S!#8v4!sP&IS!#8v~!#8v~!#8vn!&tvN!#8vi!tAO!{z_!&v?+!{z4!sA-!{z~!{zpR!{z,QO2SIT!{zE!8eS+!s4$!{z+U!{z4!sP'IU!{z~!{z~!{zp!&vaO!$Uei!tAO!{z^!&x&,!{z3!sA/!{z~!{zpU!{z,TO2SIV!#\fE!,Z$'QBi!{z-W!#\f4!sP&IW!#\f~!#\f~!#\fn!&xLN!#\fi!tAO!{z_!&ym+!{z4!sA-!{z~!{zpY!{z,XO2SIXO6OFQ::QH9QH`Q::Q4JQ26QGrQ!+T%$1hO5Q1~!s=-l!s=$|O5SIY!s@0@J!$VV'5SIZ!sB1^!s\$qO5SI[!5Ir$I\O2SI]O2g04N:SI^QG!;r^%<nQ=NQ1hQGYQI^QGp!s=+1P!s=$U!s=$o!sT,\!s=$R!s=$n!s=+<z!s=$O!s=$m!s=+3F!s=$L!s=$l!sk,R!s=$I!s=$k!s=+2n!s=$F!s=$j!sT,J!s=$B!s=$i!s=,!t&%@!s=$h!s=,B!s=$>!s=$g!s=,>!s=$<!s=$f!s=,8!s=$:!s=$e!s=,2!s=$8!s=$d!s=+7!us%5!s=$c!u\,x!s=$4!s=$a!v2,s!s=$b!s=$`!s=,o!s=$3g04OUSI_p+03\!w=,hp+01ep+01dQ5HO7!s5-H~Q5HO;!s8-I4!s849!s84>!s8$SI`!s;/@!sM4B!s84D!s84F!s84H!s84J!s84L!s84N!s84P!s84R!s84T!s84V!s84X!s8$Q::QIYQI]!wB$!{R'o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R3o!{R$|!{R$_!{R,oQ1|!wb-!{42!zzPa!s;/!zz~!zz~!zzPZQI\!zz0sQ=Np+03Z!z|3sQ1P!s?&!z~1sQ=\!s?&!{$1sQ<z!s?&!{&1sQ!64t$Z!{+3sQ=R!s?&!{-1sQ2n!s?&!{01sQ=J!s?&!{21sQ=!t2'!{41sQ=B!s?&!{61sQ=>!s?&!{81sQ=8!s?&!{:1sQ=2!s?&!{<1sQ7!v1'!{>1sQ3!%t3%G4!{%$!{@'s!s<$!wk-!{'3!zq=bp!zq~!zq~!zq[[Q4Z!zq/3xQ=NQ1q!zo23xQ1P!s=$!zm03xQ=\!s=$!zk03xQ<z!s=$!zi03xQ3F!s=$!zg03xQ=R!s=$!ze03xQ2n!s=$!zc03xQ=J!s=$!za03xQ=!t&%!z_03xQ=B!s=$!z]03xQ=>!s=$!z[03xQ=8!s=$!zY03xQ=2!s=$!zW03xQ7!us%5!z<$c!vI,qp!z:=!z$'cp!z$~!z$~!z$W!6'/,!%\v,!&ny$1CQ1CO2SIdQ:_!s4%!#B1$!&ny$!s=0oQ1|!s=6!~N%!s?5!wQ$!&oL$IdO1SIe!%uX&SIfO3eQH9eQ::QH;QH_Q!%p8$!%[c'@O2SIg!s9$GQ1=f0!%^J-pB013vSIhp+03VQH:f8Q3@Q5FQ37QFTQ!8^8$FS!<xP,4O1Q1LO3!s?3;P!s?&SIi!s[4^!s[1!&LH$!sH0s!s}:3v!s?:1S!s?7=\!sl9X!sS1:!uN45N!u5+j!sB3=<!sB+k!sB46!sB+l!tq4_!sB+m!tG'C!uy'G!s8'F!s/'I!s/'LQ4|QFSO1SIn!%{@8!s$3SIoO2O2SIpO2O6!xz$=QH^!xz3BO2SIq!xz0W!xs,rp+03UQH<f8Q3B!xs-BQ!t,'s!t,+?QH]!t,3DO2SIt!z%3!%_B$!t3'up+03TQH>f8Q3D!t3-D!t3+v!t3+AQH\g04Q0SIwQ1=QH@!&$O/]!&$O~!&$OWZQ!&$O-[O!&$OP!sV$@!s0+>!s0'!&$O'[!&$O-Ixg04QNSIyQF2!%hP$I!'ec$3Jf<Q3GO1SI{Q5FQ1=Q3JO2SI|O6QHA!w}&3J!wp/!9s=$!wj%}QI|QH2f0O6SI~i3w2AxpB213w!w\$DQH[Q!wW&B!wW&IxQ!tV&MO2!tS$HCf<Q3MO1SJ0!tS&HCO2SJ1O6QHD!tS&H5!tS/Gw!tS'!sX'5O2QH4!tX$J2!tR-EQHZf8Q3O!yX-O!yX&!5x_$HFQHYf8Q3R!sI-R!sI,HG!sL$HQHXQ::Q!%r9$!%qy$!%q[3:@O2SJ3Q!'T9$1w!%JX&!,-w%SJ4O3SJ5!s\2IjO2SJ6!s\-C!s\17O3SJ8!s\3kO2SJ9!s\-A!s\1:O3SJ;!s\3lO2SJ<Q1OQGCO1SJ=O3SJ>!sL3mO2SJ?!sL$VO1SJ@O3SJA!ud3!wm$B!tP-=!tP1CO3SJD!vH$!%sk2:FO2SJE!sb-?!sb1FO3SJG!s\3IO2SJH!s\$KO1SJIO3SJJ!sI0LO2SJK!t#-;!t#1LO3SJMO2SJNO2SJOO2SJPO2SJQO2SJRO2SJSO2SJTO2SJUO2SJVO2SJWO2!#4u/^Q3@O2Q!#;X$WQG{f9Q3@Q!#6W+G~QJW!sY3BO2Q!#6>$VQG}f9Q3BQ!#6',1QJV!sY3DO2Q!#5d$UQH0f9Q3DQ!#5Q+J5QJU!|s&!z7%!#5L'^!#5L~!#5LW[!#5L/\!#5LQ\!#5L'\!#5L'\!#5L-\!#5L-JX!#3o%:@!#3o%J4f=Q:@O!/{B$=QJ4O2SJYO6QJ5!w;&J4Q!#3l,J4!#3l'JYQ1HfB!ss$f0O6!#3h+J8QJT!wG'6!wG&!tK+Ij!tK'7f=QIj!tK,7O2SJZO6QJ8!tK'7!tK07!tK,Z!tK%Ij!tK4;QJS!tK'9!tK4k!tK':f=QIk!tK,:O2SJ[O6QJ;!tK':!tK0:!tK,[!tK&k!tK4>QJR!tK'<!tK4l!tK'=f=QIl!tK,=O2SJ\O6QJ>!tK'=!tK0=!tK,\!tK&l!tK4AQJQ!tK'?!tK4m!tK'@f=QIm!tK,@O2SJ]O6QJ!#:}&J@!tK0@!tK,]!tK&m!tK4DQJP!tK'B!tK3:C!tK'Cf=Q:C!tK,CO2SJ^O6QJ!#:u&JC!tK0C!tK,^!z/&C!tK3H3QJO!#<E&2!tK-!#=j'=Q3GO1Q!#=\$3!#=\+!#=F$!s}$3G!uJ4GQJN!uJ'E!uJ4F!uJ'Ff=Q:F!uJ,FO2SJ_O6QJG!uJ'F!uJ0F!uJ,_!uJ&F!tK4JQJM!tK'H!tK4I!tK'If=Q:I!tK,IO2SJ`O6QJJ!tK'I!tK0I!tK,`!tK&I!tK0!tB&K!tB4L!tB'Lf=Q:L!tB,LO2SJaO6QJM!tB'L!tB0L!tB,a!tB&L!tB/O!-299QH!6W\$!#p2$HW!+0@%GN!#q#-HW!+>y%GHO5SJb!s@0!+M]$GAO5SJc!s@1B!s@$?O5SJd!s@0!+\[$G=O5SJe!s@1k!s@$;O5SJf!s@1X!s@$9O5SJg!s@1E!s@$7O5SJh!s@14Q!%87$5SJi!#rO$JjO2SJkO2SJlO2SJmO2SJnO2SJoO2SJpO2QI^QHV!#:P$<zQ=NQGN!#ZH%HU!s=+1P!s=$U!s=$T!sT,\!s=$RQI_QHS!s=+GNp+01fp+01e!#WS'!s5&!#U:,!s8'V!s84!#\<+JbQJp!tr/=R!tr$H!tr2=R!tr$H!tr2=R!tr$H!#\<%!tr'=R!tu$H!#\<%HR!s=+3F!s=$L!uH$Q!s=+GH!uH>P!u64R!s84!ulRcQJo!ul0J!ul$A!ul3J!ul$A!ul3J!ul$A!ul3J!ul$A!ul3J!ul$A!#_&%!ul+J!uo$A!#_&%HP!s=+2n!s=$F!vB$O!s=+GA!vB>L!ud4N!s84!vfvdQJn!vf0F!vf$?!vf3F!vf$?!vf3F!vf$?!vf3F!vf$?!vf3F!vf$?!vf3F!vf$?!vf3F!vf$?!#bj%!vf+F!vi$?QGB!v}$N!s=+G?!v}>J!u{4!w7~!w7?eQJm!w70B!w7$=!w73B!w7$=!w73B!w7$=!w73B!w7$=!w73B!w7$=!w73B!w7$=!w73B!w7$=!w73B!w7$=!#f{%!w7+B!w:$=QG@!wN$M!s=+G=p!wN=H!v:4!w`~!w`QfQJl!w`0>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!w`3>!w`$;!#k]%!w`+>!wc$;QG>!ww$L!s=+G!v0/!ww3F!vQ4!x1~!x1cgQJk!x108!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!x138!x1$9!#ph%!x1+8!x4$9QG<!xH$K!s=+G9p!xH=D!vh4!xZ~!xZuhQJj!xZ02!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!xZ32!xZ$7!#vD%!xZ+2!x]$7QG:!xq$J!s=+G!xb/!xq3B!w#4!y'~!y'~!y'+i!#|I%!y''7\Q=NQ1a!y'27\Q1P!s=$!y'07\Q=\!s=$!y'07\Q<z!s=$!y'07\Q3F!s=$!y'07\Q=R!s=$!y'07\Q2n!s=$!y'07\Q=J!s=$!y'07\Q=!t&%!y'07\Q=B!s=$!y'07\Q=>!s=$!y'07\Q=8!s=$:!s=$J!s=,2!s=$8!yB$I!v2,ap!yB=@!w>4!yT~!yT~!yT:!-^?6!#|#'HWQ!#{F2zQGN!#{D4=RQGH!s=6JQGA!s=6FQG?!s=6BQG=!s=6>QG;!s=68QG9!s=62QG7!s=5!xT$O4Q!#},+!s$/eQHXeO4i3x2_HpB013xO!#U~7!'1p'GyO2ei3y3HmspB213y!s+$9i3z4__rc!s4$z!sq$yi3{4Hinv!s4${!5E~$n211100001012!s/$00!sF$9i3|3Hfr!s3$|!sSE}2HR!s2$}!sRCpB012!=h3%n20!sL-!'lo$i3~1!-#/$~i405Hacc!uQ$40i414Hac!uK$41i424Hsok!s4$2i433Hfb!s3$3i443Hv!s3%4i455Hpin!sk%5i464Hsc0!s4$6i473Hs!sx%7!tn$<!s+$=!u<B=!s+$>!sLB>!s+$2!sLB2!s+$?!sLB?!s+$B!vV7!sL-B!s+$C!sLBC!s+$D!sLBD!s+$1!sLB!'qR$E!sLBE!s+$H!sLB!{Z%I!sLBI!s+$J!sLBJ!s+$0!sLB!s+%K!sLBK!s+$N!sLBN!s+$O!sLBO!s+$P!sLBPpB012~!y&A2~!sR$Q!sL?213Qi482L3pB0148f0O1Q2!<1\&1O!<1\%5`Q!;wcO!;wI0=!&p6%SJqO4Q!;tji6RQ!su%!;qqh6T!su&!;nxh6V!su&!;l#h6X!su&!;i-h6Z!su&!;f5h6\!su&!;c<h6^!su&!;`Ch6`!su&!;]Jh6b!su&!;ZQh6d!su&!;WXh6f!su&!;T_h6h!su&!;Qfh6j!su&!;Nmh6l!su&!;Kth6n!su&!;H{h6p!su&!;F&h6r!su&!;C1h6t!su&!;@8=Q!:+Z+!;9$%!:&J,ZQ!;84%!+F^$aO3SJrO2SJsQ!:'/2WQ5GQ!;6Y%pO4SJtQ!;6Q+JuO3SJvO3SJwO3SJxQ!:j11JwQ!:iK-JsQJv!$oF6!$oj,!$oR:!$oL4!$o$%wQ!:iK@!/2/E!:gDa!:g'1?q!:fx+!:f5F!s+$!/1h&!:el'8fQ?wO2Q!:e98Q!:e#~!:e#/8l!&aZ$8oO2SJyeQJy!tq+!:d8$s!-:v$2Q!:cj6JsO!:cj1JuQ!:ceKQ8!:c`18wQ8yQ8~Q!:]Q1Q91Q94Q98Q!:Uw~!:Uw/9EQ9FQ9GQ!:TcTQ!$vo@!-Z[V!9or%!0z7'Jz!-[RC!:OM+!:Cx$!$u@D!6p2$yO2SJ{!:AX%>2Q23f2!:@<812!:d|+!:=u%Zp+020O!693~!693c!s+$!:=P29|eQ!:<2/!#5`+f}Q23Q:0Q9~!{g6tO4eQ!:;d-Q!:;_9JxO3O4SJ|eQJ|Q!:;Z$!:;J'Jt!#7A2JsQ!:;+'J}f0!:;+3J}O4SJ~eQJ~Q!:'Y':dQ;9Q!9rw-!9mr7!9g]~!9g]~!9g]0!9IL,!9e,D!9c=E!}7@CQ!9eD/K0!su+!9\<~!9\<2!s+$!8_@&!vKP20Q1]f7f8O2Q;oO2SK1Q9uQ!9Y|~!9Y|~!9Y|9!:Jy+!9Y|~!9Y|~!9Y|:!9T@~!9T@~!9T@D!9SaE!}rD!}E/!9Lf~!9Lf=!s+$!8i_0!v9Y!}O&!9K0~!9K0~!9K0S!}j=!9K0~!9K0|!94$-!9%O-!8fL-!8Y+-!8KY-!8A6~!8A6uQ!#FhW!#F;,!8QXDQ1CQJ{Q!8Q70!#EM'!84R$1[O!9M?~!9M?cO!84$=!8'[%Q!8#|%!7mQ&Q!7l`?Jr!7l6$K2O4SK3!sP$!7l<$!7kB$v!s+$!7i|$}Q1~Q=1!$HD$K4O2SK5O2SK6O2SK7O2SK8O2SK9O2Q!6s[$K3QK9Q::Q?kQ?XQ?|Q!6gQ&@EQ!6fu-JrO!6Y<4K2!/Xb<K2O3SK:!/Xb'K:!/Xb4K3!6fu&K8Q!6YE'K7Q!6/R'K6Q!5eA'K5Q!5CI'K4Q!4yB'4ZQAD!w;6Q!/Y33!/Y$-K2!s8'!/Y$Q!/W[4SK;O4SK<eQK<!,C9,!/R/&!/Qh'!/QI'!/Q&'!/Pc'!/PD'DUQDcO3SK=O3SK>O3SK?O3SK@O3SKAO3SKBQ!-od1KAQ!-hB1K@Q!-a@1K?Q!-Z>1K>Q!-S<1K=Q!-L:2cQEFQ!,>?2Q!,=x7KBO3SKCO3SKDeQKDQ5FQEXQK!+ip%EX!+aZ+7O!,:x55GQ!,:x-KE!+j13aQK;O5O7Q!t4%FdQKFQ!,7m07OQ!s_%!sY%K;p+03IQ!,5c$!,515Q!,5+%<O1SK!ta$:!,5+2!,4w4!,4o'!,4g+5Q76!sX,!,4T&!,4L>p!sa-<!sa+!,3L+5Q7>!s=,5Q7?!s40@!s40A!s40B!s4,T!s=-D!sK0E!s40F!s40G!s4+:W!s/&!,1$':X!s/'Y!s/'ZQ!,/[]KHQF5QE[Q!+u+4Jr!s/&!+u+R!+sg3SKI!s/%Q6{Q!+sB1JrO4QF=O3QKIQF?O9SKJQJ}!{H&5FQ!+r33!sF$O4SKK!{A%FBQ!+r-'!{A%!z{5FE!z{$SKL!#eJ'8QKK!+q{$Q!+n95KCQ!+jw0!t$/KL!+jw6QFPQFNQFQQKJO1SKM!+[],!/j4$FTf0QFUQFVQKMO2!+jL&KNQ!+j+3Q!+j#0KJ!+2M2!+ie6QF\!tJ&OO!+/Y&!#Ch$QF_!s@&P!+iVIFaQ!u80KNQ!+fCB!ts5!+f%7!tk-!+f%%!tc:!#l,DF!#s=%!+c0BFf!uC5!+_uA!uC5!+_u7!uC-f!sb%!uC4!tR'hQKM!+\y,KNQ!+\\B!tR5!+\B7!tR-!+\B%!tR2!vgFk!vg&!+YI;FmQKM!+VM,KNQ!+V0?Fo!u56!+S47!u5-!+S4%!u53!t@,!+Ro>Fq!t@6!+OY7!t@-!+OY%!t@0!vMFs!vM&!+L`;KNQ!+LC?Fv!t{6!+IG7!t{-!+IG%!t{1!s~/UQFw!s~6!+F17!s~-!+F1%!s~-!uyFy!uy&!+C8CF{!ta6!+@<4F|!ta/!+=@%!ta/!sf0!+<~2<O1SKQQG6!sT&SKR!+5RJG[QKG!tG'!+2V'5!tG9!+2</KQQG!'zq$!+/o0KR!+/o/=QK!;Gi'<O!+/o1=!+/o'KQ!+/o=<!+/o,<!+/o$KSQKQ!+/o'KQQ!+/o1!+/U2e!tx+!++M&=!++M3!++30=QGt!u{'!+%aCGv!y#%!'~e5KT!'~e=!'~K0=!'~K+!'z#-eQ!'z#?=!uT,Q!'z#Lep+!'z#$KU!tc$!%D/&eQH8O3SKVQ1~Q!'yR$!'y:$!'xt$!'x\$!'x5$!'wn$HFQ!'w=$!'w,,HJ!'t6,!#r,&SKWO2SKXO2SKYO2SKZO2SK[O2SK\O2SK]O2SK^O2SK_!|T$::QKUQK_!'c/~!'c/~!'c/~!'c/~!'c/~!'c/~!'c/O!'b42!%uBK!$+n5!%t|$!'XuqQHwQ!'X07!'W51!u0f!'QuqQH}Q!'Q57!'P:1!u0e!'JzrQI3Q!'J87I6!u0s7!u0s8Q!'C=7!'BB1!u0f<!u0s=Q!'<B$Q::QKVQK^Q!%wv+e!%wv8e!%wv-K`!s@0!%wv/Ka!sB1!%wv+Kb!#c/%cO2SKdO2QI`!tP$`QKdQIa!s2$aQKcQIb!s2$bQ4ZQIc!%Y+7eQ!%W`$KV!%W`&K!%P]&IgQ!%W6D!%Vb'!%VI'3GQ!%S4&SKe!#Mb$!%Ri'K\!t''qQ!%RF>!s_2?QK[!s_'tQ!%Qr>!s_2AQKZQ!%Qj1!%M9$KHQ3G!sP$1Q3JQI{!%7v%AQI~p!%8[+DQKY!%Mz8KH!%Mz-QJ0Q!%Mh&!%M71KX!%M74!tu'!sI$FQKW!%M74!sI+HG!{or!&-7,!0W_9!/u^61!s6D5!/wD&!/0d'O!/ulC!:jqa9^!$7[/!sr,A!0`NQ20Q1yf0O!0IQ&yO2f3!#yU9;f0Q1!+<{0QO3!+<x9p+03m!+<Q?k!+M16!#E\/!#r$%lO1f@p+01k!<=B~!<=B&0000!#m22!#3F'!#Pv$KTO2!$bl$!$e0%p!$e$,!s+$!$dxC!s+$|!sLH!$dkc!tl$!~;$!/dU$!/dt$!/f{$!/e;$!/eN$!/ea$!/f4$!$d#~!$d#~!$d#~!$d#~!$d#~!$d#~!$d#~!$d#xp!$cy'n200213v!sM%2!sV$!s'$i492b!|9%!~9%vi4:4HINP!s:$:i4;3AMS!s3$;i4<2FA!s2$<i4=3FA!s`%=i4>3FA!|z%>i4?3FA!}%%?i4@2H!s?%@i4A2H!sX%Ai4B4C18!s4%Bi4C5Vwr!>%_$4Ci4D3Vti!s3$Di4E6Vinlen!s6$Ei4F3Va!sC%Fi4G3Vn!s3%Gi4H3Vhw!s3$Hi4I3Vih!s3$Ii4J3V!$s$$4Ji4K3Vsl!s3$Ki4L5Vlo!$pU%Li4M4V!$p:&Mi4N7Vhshift!s7$Ni4O6Vhmas!sU%Oi4P3Vh!sq%Pi4Q3Vh!sa%Qi4R6Vw!sP+Ri4S3Vp!sP%Si4T4Vwsz!s4$Ti4U3Vw!sA%Ui4V3Vw!sk%V!x-$!~^$4!#3x'00!yN8!xZ%=!ytB!sL%<!sL?!yN'3x!sR$;!sRCi4W3AMB!u#$W!s_%i4X3SSZ!sf$X!t`Ci4Y3SS!~_$4Y!sSEZ3SS!|2$4Z!sSE[3SS!tb$4[!sSE\3SSS!sS$\!sSE]2TB!sR$]!sRE^3RTC!sS$^!sS=i4_2SH!vd$_i4`2MF!s2$`i4a2!}5&ai4b3MS!|A%bi4c3_H!t3$4ci4d3Hgr!s3$d!~t+!y@>3x!u-Ee2Hz!sx$e!#3nBi4f4U!#39&fi4g4UPV!~_%gi4h4UHD!s4%hi4i4UST8!s4$ii4j4UST!~}%ji4k3US!s3%ki4l3US!sN%l!#ijD!#bP&MQ35f!,Zr$!#qF,!>}D1KO1O2SKf!>}GkKO9SKg!#c0,!+c8'fJO2O3SKh!sC$!+f}G!tm$1SKi!+fz3f!,[N9f!,[K3f!,[H0SK!%dr$!s$2p!#m31e!w-O!#it%4!#it,4O2dO3Q1=e!wI;KfQG^Q1=eQKSQ1=e!$4e0!wB0!vn%!vW%!%nZ'1Q1NO2!;h?:f1Q!@Oz$W!s>5!@MQ2!sD1IQ15Q3F!@H8+3F!@H8&3J!sU;L!sU-L!sU'!w}1!?}X2!@I>&y!#m>%kO2!x-%Kk!+g+3!t6+Q!t6-Q!s_&l!s_+l!s_$!xOJi4m4Lil!#3I$mi4n4Lai!s4%ni4o4Ln!s4&oi4p3L!#:k%pi4q3L!#:3%qi4r3LIN!s3$ri4s5Lstrm!s5$si4t3LHD!s3$ti4u3LPV!s3$ui4v2LW!s2$vi4w2L!#5&$wi4x3Ls!#>6$xi4y3HwvpB014yi4z3O27!s3$zi4{3O26!s3${i4|3O25!s3$|i4}3O!0o<$4}i4~3O18!s3$~i502O9pB0150i512O!s>$51i52!v:&52i532HW!s2$3i542HK!s2$4i553HRI!s3$5i562!td%5!tP$3S!vo$]i574regs!s@$7o").
Qed.

(** the outer loop from + 0x498, fuel above avail_in (SetDict6uC.ol_loop's) *)
Lemma ol_loopA : forall f regs m s (wv : Z),
  SRI m s -> SC s -> OI s -> SREGS S sp regs -> getr regs 12 = zw (ds_lookahead s) ->
  sslots m (TSL wv) -> sslots m LSL -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word) m' s6a_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 12 = zw (ds_lookahead (setdict_outer f s))
    /\ getr R 10 = zw strm /\ SREGS S sp R /\ sslots m' (TSL wv)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  induction f as [|f IH]; intros regs m s wv HRI HK HOI HSR H12 HTS HLS H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x498 .. + 0x51c *)
  destruct (oh_entryA regs m s HRI HK HOI HSR H12 HLS H3) as (R1 & Hms1 & HSR1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loopA (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HSR1 HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HSR2 & HIR2 & HIV2 & Hfr2 & Hag2).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  pose proof HIR2 as (B12 & B13 & B14 & B15 & B16 & B17 & B5 & B6 & B7).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* + 0x5a8 .. fill_window *)
  destruct (oh_exitA R2 m2 s1 (str + n) HRI2 HK2 HSR2 B13 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3 & Hag3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6aA.SC, FillWin6aA.CSTL in HK2 |- *; dsred; clear - HK2; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : FillWin6uA.BSI s2) by (unfold FillWin6uA.BSI; subst s2; dsred; lia).
  (* fill_window *)
  assert (Q2 : getr R3 2 = zw sp) by (rewrite (Hfr3 2%bv eq_refl); exact (proj1 HSR2)).
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrA.f_deflateSetDictionary + 0x52c)) : word) HRI3 HK3 HW3
              ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB3
              ltac:(apply ret_ok_even; reflexivity) A1 Q2 A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4 & HB4 & HagF).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (HSR4 : SREGS S sp R4).
  { eapply SREGS_via; [| exact Hfr4 | reflexivity]. eapply SREGS_via; [exact HSR2 | exact Hfr3 | reflexivity]. }
  (* the frame across the passes' stores and the fill *)
  assert (D2 : disj_franges [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] sp 200)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (D3 : disj_franges [(S + 172, 4); (S + 180, 4)] sp 200)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (HTS4 : sslots m4 (TSL wv)).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HTS | reflexivity | exact Hag2 | exact D2]. }
  assert (HLS4 : sslots m4 LSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HLS | reflexivity | exact Hag2 | exact D2]. }
  (* + 0x604 *)
  destruct (oh_checkA R4 m4 s3 HRI4 HK4 HW4 HSR4 HLS4) as (R5 & Hms5 & A12 & A105 & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (Ss2 : ds_strstart s2 = str + n) by reflexivity.
  assert (Bs2 : ds_block_start s2 = ds_block_start s) by exact E15.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1. rewrite Ss2, Bs2 in C2.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3).
  { unfold SetDict6uC.OI. split; [exact HW4|]. split; [exact C3|]. unfold FillWin6uA.BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word) m s6a_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                            else ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word)) m4 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  assert (HSR5 : SREGS S sp R5) by (eapply SREGS_via; [exact HSR4 | exact Hfr5 | reflexivity]).
  (* gp / tp: no run of the pass writes them *)
  assert (G35 : getr R5 3 = getr regs 3)
    by (rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl);
        exact (Hfr1 3%bv eq_refl)).
  assert (G45 : getr R5 4 = getr regs 4)
    by (rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl);
        exact (Hfr1 4%bv eq_refl)).
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  - (* loop again *)
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f) by (rewrite Nat2Z.inj_succ in Hf; lia).
    destruct (IH R5 m4 s3 wv HRI4 HK4 HOI3 HSR5 A12 HTS4 HLS4 L3 Hf3)
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & A106 & HSR6 & HTS6 & G36 & G46).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    split; [exact A106|]. split; [exact HSR6|]. split; [exact HTS6|].
    split; [rewrite G36; exact G35 | rewrite G46; exact G45].
  - (* done: on to the tail *)
    rewrite (SetDict6uC.sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A12|]. split; [exact A105|]. split; [exact HSR5|]. split; [exact HTS4|].
    split; [exact G35 | exact G45].
Qed.

Local Abbreviation Y0 := (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)).

(** fill_window's entry (back to + 0x2d0) .. the tail's entry: + 0x5bc when the first fill left fewer than MIN_MATCH
    bytes, else + 0x5c0 after the loops (zlib 1.4; 1.3.1 + 0x3a8, + 0x694, + 0x698) *)
Theorem sd_loopsA : forall regs (wv : Z),
  getr regs 1 = ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) -> getr regs 2 = zw sp ->
  getr regs 10 = zw S -> getr regs 8 = zw 2147450880 -> getr regs 9 = zw S -> getr regs 18 = zw (S + 180) ->
  getr regs 23 = zw (S + 5932) -> getr regs 25 = zw (S + 48) -> getr regs 26 = zw wv ->
  getr regs 27 = zw ((S + 48) / 2 ^ 3 + 2147450880) -> 0 <= wv < 2 ^ 64 ->
  ds_lookahead ds = 0 -> FillWin6uA.BSI ds -> ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62 ->
  0 <= ds_high_water ds <= 2 * ws ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_fill_window) : word) mem s6a_rom)
                 (mkst R (if 3 <=? ds_lookahead (fill_window ds)
                          then ((waddr! (AddrA.f_deflateSetDictionary + 0x5c0)) : word)
                          else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m' s6a_rom)
    /\ SRI m' Y0 /\ SC Y0 /\ fw_wf ws hs Y0 /\ 0 <= ds_high_water Y0 <= 2 * ws /\ ds_lookahead Y0 < 3
    /\ getr R 2 = zw sp /\ getr R 8 = zw 2147450880 /\ getr R 9 = zw S
    /\ getr R 24 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw (ds_lookahead Y0)
    /\ (3 <= ds_lookahead (fill_window ds) -> getr R 10 = zw strm)
    /\ sslots m' (TSL wv)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs wv O1 O2 O10 O8 O9 O18 O23 O25 O26 O27 Hwv L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6aA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6aA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  destruct (sd_fw regs mem ds ((waddr! (AddrA.f_deflateSetDictionary + 0x2d0)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) O1 O2 O10)
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1 & HagF1).
  set (s1 := fill_window ds) in *.
  destruct (first_checkA R1 m1 s1 wv HRI1 HK1 HW1 A2
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact O9)
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact O18) ltac:(rewrite (Hfr1 23%bv eq_refl); exact O23)
              ltac:(rewrite (Hfr1 25%bv eq_refl); exact O25) ltac:(rewrite (Hfr1 26%bv eq_refl); exact O26)
              ltac:(rewrite (Hfr1 27%bv eq_refl); exact O27) Hwv)
    as (R2 & m2 & Hms2 & HRI2 & HTS2 & B2 & B8 & B9 & B24 & B12 & G32 & G42 & HLP).
  rewrite (Hfr1 3%bv eq_refl) in G32. rewrite (Hfr1 4%bv eq_refl) in G42.
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_fill_window) : word) mem s6a_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrA.f_deflateSetDictionary + 0x3c0)) : word)
                            else ((waddr! (AddrA.f_deflateSetDictionary + 0x5bc)) : word)) m2 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (HLP L3) as (HSR2 & HLS2).
    assert (HOI1 : OI s1).
    { unfold SetDict6uC.OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold FillWin6uA.BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loopA (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m2 s1 wv HRI2 HK1 HOI1 HSR2 B12 HTS2 HLS2 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & A103 & HSR3 & HTS3 & G33 & G43).
    pose proof HSR3 as (Q2 & Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & _).
    exists R3, m3. split; [eapply mstepsF_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|].
    split; [exact Q2|]. split; [exact Q8|]. split; [exact Q9|]. split; [exact Q24|]. split; [exact A3|].
    split; [intros _; exact A103|]. split; [exact HTS3|].
    split; [rewrite G33; exact G32 | rewrite G43; exact G42].
  - rewrite (SetDict6uC.sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m2. split; [exact Hms|]. split; [exact HRI2|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|]. split; [lia|]. split; [exact B2|]. split; [exact B8|]. split; [exact B9|].
    split; [exact B24|]. split; [exact B12|]. split; [intros; lia|]. split; [exact HTS2|].
    split; [exact G32 | exact G42].
Qed.

End SDD.
End FXG.
