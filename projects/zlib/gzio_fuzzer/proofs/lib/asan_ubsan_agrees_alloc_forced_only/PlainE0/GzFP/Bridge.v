(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Setoid.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* the port's copies first, so that the tree's modules (required below) own the short names *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Cells Step Exec ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Monad FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Layout F_fwritex F_printf_iface F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr ITree Nodes Decode Cells Step Exec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_memset F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_fwritex F_pop_arg F_printf_iface.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Bridge () := KReplay.lz_vm "##WDI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Cells4cell00!tK<6option00C!u:,Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&C!t&15Logic3iff!sy5?Relation!s6&>iff_Tran!vC%I!sp72ex!u64!t2&and00C;!vVm7PlainE04GzFP1P9F_fwritex5wfile!t9~:Printf_lib2zbC:!t7m!t/$3Lib4Step8rw_cells!t1x5Image5psegsC56Stdlib6ZArith6BinInt1Z3add!}'>Z!|^I1!yt,5Lists7ListDef3mapI!wo{6Bridge2GC!|g&!veo!t874c_of!{~:q00!w'<6of_nat!xTyCells:!y]$_size!t4t4Spec6Prelim7zlengthC!xB~idge3GPI6SN_CAP!w69or!w6>2le!xyw!#425!#6S3>!#7N'_Prop?ex_iff!#7E5!sW:@and!sX1!{:~idge8!u?$_to!#9j>Freflexive_proper_proxy!sY?I!sY,!sc0!s\7!#:$2=iff_R!s\'!x9y!#821!#>-q!#8,1!#?4r!#8$-!#@8w!#3V-!t/n!#3Q7!xMx>F_p!xO%iface!#3R%!zo??eq!{C1!#9C~!#9C$!}'AN!{h+_partial_app!#3Q=!sa,:respectful!||E8symmetr!}OKS!sU%ic!#8S~!#8S$St!#AYw!t;7;!t7'!w\B<PER!wJ>!vP3?Equivalence_PER!#HUEeq_e!s[,!tZ?@!#7=2!#Jx;3nat!#Ju@J!sr,eq_dom!#7]+!u&E<eq!#7V,!sUH!y\~!y\12GC!#ATy!t<7=!t9,!y_0!#@J,8eq_ind_r!vGE;!wJ'it!#4>~!u0$7c_to_of!#Ca~!#Ca&7SINK_sn!#8J~!#8J'!t;'".
Open Scope Z_scope.
Open Scope mspec_scope.

Module GC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Cells.
Module GSt := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Step.
Module GEx := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.Exec.
Module GIT := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.ITree.
Module GMo := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.Monad.
Module GFm := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec.FmtFp.
Module GLa := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.Layout.
Module GFw := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_fwritex.
Module GPI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_printf_iface.
Module GSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P.F_printf_snfp.

(* ---- cells ---- *)
Definition c_to (c : GC.cell) : cell :=
  match c with GC.C8 v => C8 v | GC.C4 v => C4 v | GC.C2 v => C2 v | GC.C1 b => C1 b | GC.CB n bs => CB n bs end.
Definition c_of (c : cell) : GC.cell :=
  match c with C8 v => GC.C8 v | C4 v => GC.C4 v | C2 v => GC.C2 v | C1 b => GC.C1 b | CB n bs => GC.CB n bs end.

Lemma c_to_of : forall l, map c_to (map c_of l) = l.
Proof. induction l as [|c l IH]; [reflexivity|]. cbn [map]. rewrite IH. destruct c; reflexivity. Qed.

Lemma cells_size_to : forall cs, cells_size (map c_to cs) = GC.cells_size cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_size GC.cells_size]. rewrite IH. destruct c; reflexivity. Qed.

Lemma cells_bytes_to : forall cs, cells_bytes (map c_to cs) = GC.cells_bytes cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_bytes GC.cells_bytes]. rewrite IH. destruct c; reflexivity. Qed.

Lemma cells_wf_to : forall cs, cells_wf (map c_to cs) <-> GC.cells_wf cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map cells_wf GC.cells_wf]. rewrite IH. destruct c; reflexivity. Qed.

Lemma rw_cells_to : forall segs m A cs, rw_cells segs m A (map c_to cs) <-> GSt.rw_cells segs m A cs.
Proof.
  intros. unfold rw_cells, GSt.rw_cells, cells_at, GC.cells_at.
  rewrite cells_wf_to, cells_bytes_to, cells_size_to. reflexivity.
Qed.

(* ---- the sink and the canary cells ---- *)
Lemma wfile_to : forall m Fp fl0 j1 j2 lbfw B content junk,
  GFw.wfile m Fp fl0 j1 j2 lbfw B content junk <-> wfile m Fp fl0 j1 j2 lbfw B content junk.
Proof. intros. unfold GFw.wfile, wfile. rewrite <- !rw_cells_to. reflexivity. Qed.

Lemma sink_to : forall Fp fl0 j1 j2 lbfw frest B TOP m o,
  GPI.SINK_sn Fp fl0 j1 j2 lbfw (map c_of frest) B TOP m o <-> SINK_sn Fp fl0 j1 j2 lbfw frest B TOP m o.
Proof.
  ltac2:(KReplay.run1z (kr_t_Bridge ()) [] "##DJp%1p%2p'2g0000S10g000NS11g0011S12g001OS13Q!s%$g0024S14O1O1S15O1S16!s2%7g002YS18Q17O1S19Q19Q11Q12Q!sc'Q!sR%!s$%S1:Q18g0039S1;O1Q10!s%$:g004V!sk$pB1000Q18Q10O1g0058S1<p-0g0062S1=g006KS1>g007<S1?!tA$9g007VS1@g0081f2f:f9f8f7f6f4g009\S1Af1O1f0O9S1BQ!sO$;Eg00<hS1Cf2g00>IS1Df:g00>fS1E!ur+?DS1F!s4$FQ15!uC,O1S1GO2S1Hg00?iS1IQ1;g00@ES1Jg00AoS1Kf5O4S1LO4S1M!tD%CTS1NQ!w:$CnS1Og00DNQ1LO1S1PO1S1QQ!tK'Q!tF,3Q!wF%!tK/RO3S1SQ1@Q!sw$Q1Dg00F4S1TQ10f1O2Q1TQ17f0O2S1UO2g00GYS1VO3!tX%IDS1Wg00I^S1XQ1Df4Q1VO2f:O2Q!s7%:!tY-!t\/F!t\4O1S1YO2f4O2S1ZO2!td$Xf3!ss&f3f4O2O2S1[!s,%\O2S1]O2S1^O2i204junkpB0120S1_O2Q!xG'!ty%J:S1`!xE1Q!x@/aQ1^O2!sf'bO2S1cg00K`S1d!sk$_Q1b!y=%LQS1eQ1BQ1ag00MC!s|<Q1^Q1^g00NlS1fp-0Q!z;$O_S1g!s4+PUS1hO3S1iQ1^O4O6!tR%O4!u7/Q!u23g00QES1j!t9,@g00RiS1kg00TGS1lf2Q1Hf5O4!xN-Og00UcS1mf!zE$Q1R!x9$!xm/WDS1n!xm+n!xm+o!xm$XdS1p!sZ&WQ!xc+p!xc'!x#$!wh$!s$%!uC&2S1qQ1qg00ZPS1r!us$qO2S1sQ!}Q$Q1=Q1>Q1c!uk1a!s+$kQ1C!uC$Q1IQ1J!|2%[<S1tQ!{~%uO4S1vQ!x|%w!x4,xO2S1yQ!x/&bQ1x!x/%\aS1zp-0!s%%i211BpB1121!wX%]\S1{!sB%!tf$=O4S1|!tY$e!tb$!x9&Q1iQ1aO4S1}!xX$w!sF$MQ1vg00^CS1~!xS+^n!s<%_^!uB,LO4g00aK!s80O6Q1]!s%$!t3/]O4O6O;!y0,q!s%$!v[2y!v[7v!xl/Q1mQ1uO1S20O1S2!xn%S22Q!|\$23O2S24!v^+25O2!v['xQ25!s/$!vV,!vQ+Q!v;0}Q1wQ24!sPCv!uX1vO4Q1]Q23!sC$SQ22g00c7!u,$N!#7o&c`!s61dR!s0$O3Q1QQ21g00eCg00f0S26Q10i221n!tJ$2Q1{Q!s:$Q1NQ26O1!sl'O4S27Q1g!sD%!sS&27g00fO!sX,!t>&gF!sZ&O3!vk$PQ20Q1~!sN$!s}%g00h5!t/%20g00hdQ1L!s=$jR!s0$O6O7Q1R!s%$r!t+$RO2O9Q1\!s%$!v1/\!xc%!xe6g00l@Q18Q1;O1f4!s0'!s_$!#3:03f;!#3<'5Q1Af2!#35'!|f&3Q1Df;Q1GO2S28f1!#350Q1mf1!#307Q!#8r$2O2Q1UO2Q!#8c%!~t,5!#8Y$;!#8Y';Q1YO2f5O2S29!#8-'4!sH&f4f5O2O2S2:!#3D4!uMBj!uM3lf3Q28f6!uC56!uC:n!uC+oO2Q!#5935!#59$;O2Q!u2$!ts7O2i231l!s5$3g00l^!x;'hQ1qO4!#4l'Q1t!s2$;!s5$Kf4O4S2;!~l$mLf4!y;$:O:O:!#3B$o4!#8E'5Q2;f3f2f1f0O:g010`!sB,f4!sA,O2ei241o!t[$4i251m!s1$5i263TOP!s3$!#9`$1i275frest!s5$7i284lbfw!s4$8i292j!uY%9i2:2j1!s2$:i2;3fl0!s3$;i2<2Fp!s2$<o").
Qed.

Lemma ssp_to : forall m c, GLa.ssp_cells m c <-> ssp_cells m c.
Proof. intros. unfold GLa.ssp_cells, ssp_cells. rewrite <- !rw_cells_to. reflexivity. Qed.

(* ---- runs ---- *)
Lemma msteps_to : forall segs a b, GEx.msteps segs a b -> msteps segs a b.
Proof. intros segs a b H. induction H as [ms|ms ms1 ms2 S _ IH]; [apply msteps_refl|]. eapply msteps_cons; [exact S|exact IH]. Qed.

Lemma evt_to : forall segs (P Q : machine_state -> Prop) ms,
  GEx.evt segs P ms -> (forall ms', P ms' -> Q ms') -> evt segs Q ms.
Proof. intros segs P Q ms (ms' & S & HP) H. exists ms'. split; [apply msteps_to; exact S|apply H; exact HP]. Qed.

Lemma post_to : forall Fp fl0 j1 j2 lbfw frest B TOP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m
    r st ms,
  GPI.fpcall_post Fp B 80 (GPI.SINK_sn Fp fl0 j1 j2 lbfw (map c_of frest) B TOP)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms ->
  fpcall_post Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m r st ms.
Proof.
  intros until ms.
  intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ft & fc' & m' &
          HMS & MU & WM & MI & FRM & REG & ST & SK & SSP).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, Ft, fc', m'.
  split; [exact HMS|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FRM|].
  split; [exact REG|]. split; [exact ST|]. split; [apply sink_to; exact SK|]. apply ssp_to; exact SSP.
Qed.

(* ---- the formatter output and the statement ---- *)
Section GetPut.
  Variable segs : list Segment.
  Context {St : Type}.
  Lemma implM_get_l : forall {B} (k : St -> M St B) s Q ms,
    implM segs (k s) s Q ms -> implM segs (mbind mget k) s Q ms.
  Proof. intros. exact H. Qed.
  Lemma implM_put_l : forall {B} (s' : St) (k : unit -> M St B) s Q ms,
    implM segs (k tt) s' Q ms -> implM segs (mbind (mput s') k) s Q ms.
  Proof. intros. exact H. Qed.
End GetPut.

(* musl's fmt_fp output into the 80-byte vsnprintf buffer (libiec61850's OUTFP_sn over the tree's monad) *)
Definition OUTFP_snf (y w p fl t : Z) : M (list Z) Z :=
  o <- mget ;;
  match GFm.fmt_fp o y w p fl t with
  | Some (o1, r) => if zlength o1 <=? SN_CAP then (mput o1 ;;; mret r) else munr
  | None => munr
  end.

Theorem sn_fpcall_gz : forall Fp fl0 j1 j2 lbfw frest B TOP c, GSF.fpc_f c ->
  fpcall_stmt Fp B 80 (SINK_sn Fp fl0 j1 j2 lbfw frest B TOP) (TOPOK_sn TOP) OUTFP_snf c.
Proof.
  intros Fp fl0 j1 j2 lbfw frest B TOP c Hc.
  pose proof (GSF.sn_fpcall Fp fl0 j1 j2 lbfw (map c_of frest) B TOP c Hc) as G.
  destruct c as [[[[y w] p] fl] t].
  unfold fpcall_stmt. unfold GPI.fpcall_stmt in G.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo
         canary HS Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO SPHI TQ SSP MI FRM D1 D2.
  specialize (G ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st
                lo canary (proj2 (sink_to _ _ _ _ _ _ _ _ _ _) HS) Hy Ha0 Ha3 Ha4 Ha5 Ha6 Ha7 Hw Hp Hfl Ht Hta ST LO GLO
                SPHI TQ (proj2 (ssp_to _ _) SSP) MI FRM D1 D2).
  unfold OUTFP_snf. apply implM_get_l.
  destruct (GFm.fmt_fp st y w p fl t) as [[o1 r]|] eqn:HM; [|apply implM_unr].
  unfold zlength, SN_CAP. destruct (Z.leb_spec0 (Z.of_nat (length o1)) 80) as [FIT|NOFIT]; [|apply implM_unr].
  apply implM_put_l. apply implM_ret.
  unfold GMo.implM in G. rewrite (GSF.OUTFP_sn_eq y w p fl t st o1 r HM FIT) in G.
  cbn [GIT.impl] in G.
  eapply evt_to; [exact G|]. intros ms' P. cbn [GIT.epost fst snd] in P. apply post_to. exact P.
Qed.
